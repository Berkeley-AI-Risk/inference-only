(in-package "SV")

(include-book "projection-column-records" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; The shared advance controls every data register and every validity bit.
; A valid stage has a row and meaningful data. An invalid stage hides its
; unreset payload, without requiring the physical payload flops to be zero.
(defund fq468-projection-scale-valid (stage engine k outs)
  (logbitp stage (fq468-projection-tile-pin 'scale-valid engine k outs)))

(defund fq468-projection-scale-tile-data (row tile-map k outs)
  (list row
        (logext 35 (fq468-projection-tile-pin 'dot tile-map k outs))
        (fq468-projection-tile-pin 'multiplier tile-map k outs)
        (logext 8 (fq468-projection-tile-pin 'exponent tile-map k outs))))

(defund fq468-projection-scale-issued-data (engine tiles k outs)
  (and (equal (fq468-projection-tile-pin 'issue engine k outs) 1)
       (let* ((row (loghead 6 (fq468-projection-tile-pin 'issue-row engine k outs)))
              (tile-map (nth (logtail 4 row) tiles)))
         (fq468-projection-scale-tile-data row tile-map (+ 2 k) outs))))

(defund fq468-projection-scale-captured-stages (engine tiles k outs)
  (list
   (and (fq468-projection-scale-valid 0 engine k outs)
        (fq468-projection-scale-tile-data
         (fq468-projection-tile-pin 'row-0 engine k outs)
         (nth (fq468-projection-tile-pin 'selected-tile engine k outs) tiles) k outs))
   (and (fq468-projection-scale-valid 1 engine k outs)
        (list (fq468-projection-tile-pin 'row-1 engine k outs)
              (fq468-projection-tile-pin 'low-operand engine k outs)
              (logext 27 (fq468-projection-tile-pin 'high-operand engine k outs))
              (fq468-projection-tile-pin 'scale-operand engine k outs)
              (logext 8 (fq468-projection-tile-pin 'exp-1 engine k outs))))
   (and (fq468-projection-scale-valid 2 engine k outs)
        (list (fq468-projection-tile-pin 'row-2 engine k outs)
              (fq468-projection-tile-pin 'low-product engine k outs)
              (logext 48 (fq468-projection-tile-pin 'high-product engine k outs))
              (logext 8 (fq468-projection-tile-pin 'exp-2 engine k outs))))
   (and (fq468-projection-scale-valid 3 engine k outs)
        (list (fq468-projection-tile-pin 'row-3 engine k outs)
              (logext 50 (fq468-projection-tile-pin 'scale-result engine k outs))
              (logext 8 (fq468-projection-tile-pin 'exp-3 engine k outs))))))

(defund fq468-projection-scale-split-operands (record)
  (and record
       (list (car record)
             (loghead 25 (cadr record))
             (logext 10 (logtail 25 (cadr record)))
             (caddr record)
             (cadddr record))))

(defund fq468-projection-scale-products (record)
  (and record
       (list (car record)
             (loghead 48 (* (cadr record) (cadddr record)))
             (logext 48 (* (caddr record) (cadddr record)))
             (nth 4 record))))

(defund fq468-projection-scale-add-products (record)
  (and record
       (list (car record)
             (logext 50 (+ (cadr record) (* (expt 2 25) (caddr record))))
             (cadddr record))))

(defund fq468-projection-scale-advance (engine k outs)
  (equal (fq468-projection-tile-pin 'scale-advance engine k outs) 1))

(defund fq468-projection-scale-flush (engine k outs)
  (let ((phase (fq468-projection-engine-phase engine k outs)))
    (or (equal (fq468-projection-tile-pin 'reset-n engine k outs) 0)
        (equal (fq468-projection-tile-pin 'reset-n engine (+ 1 k) outs) 0)
        (equal (fq468-projection-tile-pin 'reset-n engine (+ 2 k) outs) 0)
        (equal (fq468-projection-tile-pin 'clear engine k outs) 1)
        (equal (fq468-projection-tile-pin 'control-error engine k outs) 1)
        (equal (fq468-projection-tile-pin 'x-error engine k outs) 1)
        (and (equal phase 0)
             (equal (fq468-projection-tile-pin 'start-fire engine k outs) 1)
             (equal (fq468-projection-tile-pin 'descriptor-ok engine k outs) 1))
        (equal phase 6) (equal phase 7))))

; The start, reset and fail/clear contacts qualify scale-flush. The stage
; equations refer to the uncancelled data at the same sampled rising edge.
(defund fq468-projection-scale-clock (engine tiles k outs)
  (let* ((old (fq468-projection-scale-captured-stages engine tiles k outs))
         (new (fq468-projection-scale-captured-stages engine tiles (+ 2 k) outs))
         (issued (fq468-projection-scale-issued-data engine tiles k outs)))
    (equal new
           (cond ((fq468-projection-scale-flush engine k outs) '(nil nil nil nil))
                 ((fq468-projection-scale-advance engine k outs)
                  (list issued
                        (fq468-projection-scale-split-operands (nth 0 old))
                        (fq468-projection-scale-products (nth 1 old))
                        (fq468-projection-scale-add-products (nth 2 old))))
                 (t old)))))

(defun fq468-projection-scale-window (n k engine tiles outs)
  (if (zp n)
      t
    (and (fq468-projection-scale-window (1- n) k engine tiles outs)
         (fq468-projection-scale-clock engine tiles (+ k (* 2 (1- n))) outs))))

; Each token carries the original issue clock ordinal and its row, dot and metadata.
; The four positions move only on advance. Bubbles occupy positions too.
(defun fq468-projection-scale-history (n k engine tiles outs)
  (if (zp n)
      '(nil nil nil nil)
    (let* ((clock (+ k (* 2 (1- n))))
           (prior (fq468-projection-scale-history (1- n) k engine tiles outs))
           (issued (fq468-projection-scale-issued-data engine tiles clock outs)))
      (cond ((fq468-projection-scale-flush engine clock outs) '(nil nil nil nil))
            ((fq468-projection-scale-advance engine clock outs)
             (list (and issued (cons (1- n) issued)) (nth 0 prior) (nth 1 prior) (nth 2 prior)))
            (t prior)))))

(defund fq468-projection-scale-token-stages (history)
  (list (cdr (nth 0 history))
        (fq468-projection-scale-split-operands (cdr (nth 1 history)))
        (fq468-projection-scale-products
         (fq468-projection-scale-split-operands (cdr (nth 2 history))))
        (fq468-projection-scale-add-products
         (fq468-projection-scale-products
          (fq468-projection-scale-split-operands (cdr (nth 3 history)))))))

(defthm fq468-projection-sampled-postscale-follows-the-issue-history
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs))
           (equal (fq468-projection-scale-captured-stages engine tiles (+ k (* 2 n)) outs)
                  (fq468-projection-scale-token-stages
                   (fq468-projection-scale-history n k engine tiles outs))))
  :hints (("Goal" :induct (fq468-projection-scale-history n k engine tiles outs)
           :in-theory (enable fq468-projection-scale-clock fq468-projection-scale-token-stages))))

(defund fq468-projection-scale-token-origin (token k stop engine tiles outs)
  (let ((clock (+ k (* 2 (car token)))))
    (implies token
             (and (consp token) (natp (car token)) (< (car token) stop)
                  (not (fq468-projection-scale-flush engine clock outs))
                  (fq468-projection-scale-advance engine clock outs)
                  (fq468-projection-scale-issued-data engine tiles clock outs)
                  (equal (cdr token) (fq468-projection-scale-issued-data engine tiles clock outs))))))

(local (defthm fq468-projection-scale-token-origin-extends-to-a-later-sample
  (implies (and (fq468-projection-scale-token-origin token k stop engine tiles outs)
                (natp stop) (natp later) (<= stop later))
           (fq468-projection-scale-token-origin token k later engine tiles outs))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-token-origin)))
  :rule-classes nil))

(defthm fq468-projection-postscale-history-tokens-have-earlier-physical-issues
  (let ((hist (fq468-projection-scale-history n k engine tiles outs)))
    (implies (and (natp n) (natp k))
             (and (fq468-projection-scale-token-origin (nth 0 hist) k n engine tiles outs)
                  (fq468-projection-scale-token-origin (nth 1 hist) k n engine tiles outs)
                  (fq468-projection-scale-token-origin (nth 2 hist) k n engine tiles outs)
                  (fq468-projection-scale-token-origin (nth 3 hist) k n engine tiles outs))))
  :hints (("Goal" :induct (fq468-projection-scale-history n k engine tiles outs)
           :in-theory (enable fq468-projection-scale-token-origin))))

; This is the serializer-facing result gate and the physical output fields.
(defund fq468-projection-scale-output-clock (engine k outs)
  (let* ((valid (fq468-projection-tile-pin 'result-valid engine k outs))
         (publish (and (equal (fq468-projection-engine-phase engine k outs) 4)
                       (equal (fq468-projection-tile-pin 'live engine k outs) 1)
                       (fq468-projection-scale-valid 3 engine k outs))))
    (and (equal valid (if publish 1 0))
         (implies publish
                  (and (equal (fq468-projection-tile-pin 'result-row engine k outs)
                              (+ (fq468-projection-tile-pin 'row-base engine k outs)
                                 (fq468-projection-tile-pin 'row-3 engine k outs)))
                       (equal (fq468-projection-tile-pin 'result-raw engine k outs)
                              (fq468-projection-tile-pin 'scale-result engine k outs))
                       (equal (fq468-projection-tile-pin 'result-exponent engine k outs)
                              (fq468-projection-tile-pin 'exp-3 engine k outs)))))))

(local (defthm fq468-projection-scale-serialized-value-is-the-postscale-function
  (let ((result (fq468-projection-scale-add-products
                 (fq468-projection-scale-products (fq468-projection-scale-split-operands record)))))
    (equal result (and record (list (car record)
                                    (fq468-projection-postscale (cadr record) (caddr record))
                                    (cadddr record)))))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-add-products fq468-projection-scale-products
                                   fq468-projection-scale-split-operands fq468-projection-postscale)))))

(defthm fq468-projection-scale-published-slot-of-sampled-stages
  (equal (nth 3 (fq468-projection-scale-captured-stages engine tiles k outs))
         (and (fq468-projection-scale-valid 3 engine k outs)
              (list (fq468-projection-tile-pin 'row-3 engine k outs)
                    (logext 50 (fq468-projection-tile-pin 'scale-result engine k outs))
                    (logext 8 (fq468-projection-tile-pin 'exp-3 engine k outs)))))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-captured-stages))))

(defthm fq468-projection-scale-published-slot-of-token-stages
  (let ((record (cdr (nth 3 history))))
    (equal (nth 3 (fq468-projection-scale-token-stages history))
           (and record (list (car record) (fq468-projection-postscale (cadr record) (caddr record))
                             (cadddr record)))))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-token-stages))))

(defthm fq468-projection-scale-published-slot-follows-the-issue-history
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs))
           (equal (nth 3 (fq468-projection-scale-captured-stages engine tiles (+ k (* 2 n)) outs))
                  (nth 3 (fq468-projection-scale-token-stages
                          (fq468-projection-scale-history n k engine tiles outs)))))
  :hints (("Goal"
           :use fq468-projection-sampled-postscale-follows-the-issue-history
           :in-theory (disable fq468-projection-sampled-postscale-follows-the-issue-history
                               fq468-projection-scale-published-slot-of-sampled-stages
                               fq468-projection-scale-published-slot-of-token-stages
                               fq468-projection-scale-window fq468-projection-scale-history nth)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-offered-postscale-result-is-from-its-original-issue
  (let* ((clock (+ k (* 2 n)))
         (token (nth 3 (fq468-projection-scale-history n k engine tiles outs)))
         (record (cdr token)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine clock outs) 1))
             (and (consp token)
                  (fq468-projection-scale-token-origin token k n engine tiles outs)
                  (equal (fq468-projection-tile-pin 'result-row engine clock outs)
                         (+ (fq468-projection-tile-pin 'row-base engine clock outs) (car record)))
                  (equal (logext 50 (fq468-projection-tile-pin 'result-raw engine clock outs))
                         (fq468-projection-postscale (cadr record) (caddr record)))
                  (equal (logext 8 (fq468-projection-tile-pin 'result-exponent engine clock outs))
                         (cadddr record)))))
  :hints (("Goal"
           :use (fq468-projection-scale-published-slot-follows-the-issue-history
                 fq468-projection-postscale-history-tokens-have-earlier-physical-issues)
           :in-theory (e/d (fq468-projection-scale-output-clock fq468-projection-scale-token-origin)
                           (fq468-projection-sampled-postscale-follows-the-issue-history
                            fq468-projection-postscale-history-tokens-have-earlier-physical-issues
                            fq468-projection-scale-captured-stages fq468-projection-scale-token-stages
                            fq468-projection-scale-window fq468-projection-scale-history
                            fq468-projection-postscale nth logext))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
