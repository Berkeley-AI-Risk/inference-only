(in-package "SV")

(include-book "projection-postscale-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-projection-scale-retired-tokens (events)
  (if (endp events)
      nil
    (if (eq (caar events) :retired)
        (cons (cdar events) (fq468-projection-scale-retired-tokens (cdr events)))
      (fq468-projection-scale-retired-tokens (cdr events)))))

(defund fq468-projection-scale-output-record (engine k outs)
  (list (- (fq468-projection-tile-pin 'result-row engine k outs)
           (fq468-projection-tile-pin 'row-base engine k outs))
        (logext 50 (fq468-projection-tile-pin 'result-raw engine k outs))
        (logext 8 (fq468-projection-tile-pin 'result-exponent engine k outs))))

(defun fq468-projection-scale-observed-results (n k engine outs)
  (if (zp n)
      nil
    (let* ((clock (+ k (* 2 (1- n))))
           (prior (fq468-projection-scale-observed-results (1- n) k engine outs)))
      (if (fq468-projection-scale-takes-result engine clock outs)
          (append prior (list (fq468-projection-scale-output-record engine clock outs)))
        prior))))

(defun fq468-projection-scale-token-results (tokens)
  (if (endp tokens)
      nil
    (let ((record (cdar tokens)))
      (cons (list (car record) (fq468-projection-postscale (cadr record) (caddr record)) (cadddr record))
            (fq468-projection-scale-token-results (cdr tokens))))))

(local (defthm fq468-projection-scale-discarding-produces-no-retired-token
  (equal (fq468-projection-scale-retired-tokens (fq468-projection-scale-mark-discarded tokens)) nil)))

(local (defthm fq468-projection-scale-retiring-follows-the-physical-handshake
  (implies (implies take (and advance (nth 3 slots)))
           (equal (fq468-projection-scale-retired-tokens
                   (fq468-projection-scale-exit-events slots advance flush take))
                  (and take (list (nth 3 slots)))))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-exit-events)))
  :rule-classes nil))

(local (defthm fq468-projection-scale-appending-events-appends-retired-tokens
  (equal (fq468-projection-scale-retired-tokens (append left right))
         (append (fq468-projection-scale-retired-tokens left) (fq468-projection-scale-retired-tokens right)))))

(local (defthm fq468-projection-scale-token-results-append
  (equal (fq468-projection-scale-token-results (append left right))
         (append (fq468-projection-scale-token-results left) (fq468-projection-scale-token-results right)))))

(local (defthm fq468-projection-scale-issued-row-is-numeric
  (implies (fq468-projection-scale-issued-data engine tiles k outs)
           (integerp (car (fq468-projection-scale-issued-data engine tiles k outs))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-scale-issued-data fq468-projection-scale-tile-data)
                                 (loghead logtail logext nth))))))

(local (defthm fq468-projection-scale-one-observed-result-has-the-issued-data
  (let* ((clock (+ k (* 2 n)))
         (token (nth 3 (fq468-projection-scale-history n k engine tiles outs))))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-takes-result engine clock outs))
             (equal (list (fq468-projection-scale-output-record engine clock outs))
                    (fq468-projection-scale-token-results (list token)))))
  :hints (("Goal"
           :use (fq468-projection-offered-postscale-result-is-from-its-original-issue
                 (:instance fq468-projection-scale-issued-row-is-numeric
                            (k (+ k (* 2 (car (nth 3 (fq468-projection-scale-history n k engine tiles outs))))))))
           :in-theory (e/d (fq468-projection-scale-takes-result fq468-projection-scale-output-record
                            fq468-projection-scale-token-origin)
                           (fq468-projection-scale-window fq468-projection-scale-history
                            fq468-projection-postscale logext nth))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-scale-physical-results-are-the-ordered-retirements
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs)
                (fq468-projection-scale-retirement-window n k engine outs))
           (equal (fq468-projection-scale-observed-results n k engine outs)
                  (fq468-projection-scale-token-results
                   (fq468-projection-scale-retired-tokens (fq468-projection-scale-events n k engine tiles outs)))))
  :hints (("Goal"
           :induct (fq468-projection-scale-observed-results n k engine outs)
           :in-theory (disable fq468-projection-scale-history))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-scale-handshake-requires-a-valid-slot-and-advance (n (1- n)))
                 (:instance fq468-projection-scale-one-observed-result-has-the-issued-data (n (1- n)))
                 (:instance fq468-projection-scale-retiring-follows-the-physical-handshake
                            (slots (fq468-projection-scale-history (1- n) k engine tiles outs))
                            (advance (fq468-projection-scale-advance engine (+ k (* 2 (1- n))) outs))
                            (flush (fq468-projection-scale-flush engine (+ k (* 2 (1- n))) outs))
                            (take (fq468-projection-scale-takes-result engine (+ k (* 2 (1- n))) outs)))))
          ("Subgoal *1/3"
           :use ((:instance fq468-projection-scale-retiring-follows-the-physical-handshake
                            (slots (fq468-projection-scale-history (1- n) k engine tiles outs))
                            (advance (fq468-projection-scale-advance engine (+ k (* 2 (1- n))) outs))
                            (flush (fq468-projection-scale-flush engine (+ k (* 2 (1- n))) outs))
                            (take (fq468-projection-scale-takes-result engine (+ k (* 2 (1- n))) outs))))))
  :rule-classes nil)
