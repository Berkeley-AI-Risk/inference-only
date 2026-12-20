(in-package "SV")

(include-book "projection-result-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-normalizer-takes-row (normalizer k outs)
  (and (equal (fq468-projection-tile-pin 'input-valid normalizer k outs) 1)
       (equal (fq468-projection-tile-pin 'input-ready normalizer k outs) 1)))

; This is the ordinary projection phase only. Other phases can supply
; independent normalizer inputs. The input index slices the 13-bit offer.
(defund fq468-projection-normalizer-input-clock (wrapper normalizer datapath k outs)
  (let ((live (and (equal (fq468-projection-tile-pin 'fault datapath k outs) 0)
                   (equal (fq468-projection-tile-pin 'clear datapath k outs) 0)))
        (row (fq468-projection-tile-pin 'result-row wrapper k outs)))
    (and (equal (fq468-projection-tile-pin 'phase datapath k outs) 2)
         (unsigned-byte-p 13 row)
         (<= (fq468-projection-tile-pin 'rows wrapper k outs) 1024)
         (equal (fq468-projection-tile-pin 'result-ready wrapper k outs)
                (if live (fq468-projection-tile-pin 'input-ready normalizer k outs) 0))
         (equal (fq468-projection-tile-pin 'input-valid normalizer k outs)
                (if live (fq468-projection-tile-pin 'result-valid wrapper k outs) 0))
         (equal (fq468-projection-tile-pin 'input-row normalizer k outs)
                (if live (loghead 10 row) 0))
         (equal (fq468-projection-tile-pin 'input-raw normalizer k outs)
                (if live (fq468-projection-tile-pin 'result-raw wrapper k outs) 0))
         (equal (fq468-projection-tile-pin 'input-exponent normalizer k outs)
                (if live (fq468-projection-tile-pin 'result-exponent wrapper k outs) 0))
         (equal (fq468-projection-tile-pin 'input-last normalizer k outs)
                (if live (fq468-projection-tile-pin 'result-last wrapper k outs) 0)))))

(defund fq468-projection-normalizer-observed-row (engine normalizer k outs)
  (list (- (fq468-projection-tile-pin 'input-row normalizer k outs)
           (fq468-projection-tile-pin 'row-base engine k outs))
        (logext 50 (fq468-projection-tile-pin 'input-raw normalizer k outs))
        (logext 8 (fq468-projection-tile-pin 'input-exponent normalizer k outs))))

(defthm fq468-projection-normalizer-accepts-the-exact-wrapper-result
  (let ((take (fq468-projection-normalizer-takes-row normalizer k outs))
        (row (fq468-projection-tile-pin 'result-row wrapper k outs))
        (total (fq468-projection-tile-pin 'rows wrapper k outs)))
    (implies (and (fq468-projection-normalizer-input-clock wrapper normalizer datapath k outs)
                  (fq468-projection-result-wrapper-clock engine wrapper k outs))
             (and (equal take (fq468-projection-wrapper-takes-result wrapper k outs))
                  (implies take
                           (and (equal (fq468-projection-tile-pin 'input-row normalizer k outs) row)
                                (equal (fq468-projection-normalizer-observed-row engine normalizer k outs)
                                       (fq468-projection-result-wrapper-record engine wrapper k outs))
                                (implies (posp total)
                                         (equal (fq468-projection-tile-pin 'input-last normalizer k outs)
                                                (if (equal row (1- total)) 1 0))))))))
  :hints (("Goal"
           :use (fq468-projection-wrapper-authorizes-the-expected-in-range-result)
           :in-theory (e/d (fq468-projection-normalizer-input-clock fq468-projection-normalizer-takes-row
                            fq468-projection-wrapper-takes-result fq468-projection-result-wrapper-clock
                            fq468-projection-normalizer-observed-row fq468-projection-result-wrapper-record
                            unsigned-byte-p integer-range-p acl2::loghead-identity)
                           (loghead logext))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-normalizer-input-window (n k wrapper normalizer datapath outs)
  (if (zp n)
      t
    (and (fq468-projection-normalizer-input-window (1- n) k wrapper normalizer datapath outs)
         (fq468-projection-normalizer-input-clock wrapper normalizer datapath (+ k (* 2 (1- n))) outs))))

(defun fq468-projection-normalizer-observed-rows (n k engine normalizer outs)
  (if (zp n)
      nil
    (let* ((clock (+ k (* 2 (1- n))))
           (prior (fq468-projection-normalizer-observed-rows (1- n) k engine normalizer outs)))
      (if (fq468-projection-normalizer-takes-row normalizer clock outs)
          (append prior (list (fq468-projection-normalizer-observed-row engine normalizer clock outs)))
        prior))))

(defthm fq468-projection-normalizer-receives-the-ordered-wrapper-results
  (implies (and (natp n)
                (fq468-projection-normalizer-input-window n k wrapper normalizer datapath outs)
                (fq468-projection-wrapper-result-window n k engine wrapper outs))
           (equal (fq468-projection-normalizer-observed-rows n k engine normalizer outs)
                  (fq468-projection-wrapper-observed-results n k engine wrapper outs)))
  :hints (("Goal" :induct (fq468-projection-normalizer-input-window n k wrapper normalizer datapath outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-normalizer-accepts-the-exact-wrapper-result
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defthm fq468-projection-normalizer-receives-the-complete-reference-group-at-done
  (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                (equal (fq468-projection-emit-count engine k outs) 0)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs)
                (fq468-projection-scale-retirement-window n k engine outs)
                (fq468-projection-emit-window n k lanes engine outs)
                (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                (fq468-projection-wrapper-result-window n k engine wrapper outs)
                (fq468-projection-normalizer-input-window n k wrapper normalizer datapath outs)
                (equal (len xs) 256) (fq468-projection-a16-list-p xs)
                (equal (fq468-projection-engine-phase engine (+ k (* 2 n)) outs) 5))
           (equal (fq468-projection-normalizer-observed-rows n k engine normalizer outs)
                  (fq468-projection-model-row-records
                   (fq468-projection-emit-row-prefix lanes) xs stripes meta input-exp)))
  :hints (("Goal"
           :use (fq468-projection-normalizer-receives-the-ordered-wrapper-results
                 fq468-projection-wrapper-receives-the-complete-reference-group-at-done)
           :in-theory (disable fq468-projection-scale-window fq468-projection-scale-model-window
                               fq468-projection-emit-window fq468-projection-scale-retirement-window
                               fq468-projection-wrapper-result-window fq468-projection-a16-list-p
                               fq468-projection-normalizer-input-window fq468-projection-normalizer-observed-rows
                               fq468-projection-wrapper-observed-results fq468-projection-emit-row-prefix
                               fq468-projection-model-row-records)
           :do-not-induct t))
  :rule-classes nil)
