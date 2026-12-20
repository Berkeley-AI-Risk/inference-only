(in-package "SV")

(include-book "projection-postscale-results" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund fq468-projection-emit-count (engine k outs)
  (fq468-projection-tile-pin 'issue-row engine k outs))

; This is one uninterrupted EMIT interval, starting with the empty pipeline
; after drain. The DONE phase on the following sample is permitted.
(defund fq468-projection-emit-clock (lanes engine k outs)
  (let* ((count (fq468-projection-emit-count engine k outs))
         (next (+ 2 k))
         (issue (and (< count lanes) (fq468-projection-scale-advance engine k outs)))
         (last (equal (fq468-projection-tile-pin 'result-last engine k outs) 1)))
    (and (natp count) (<= count lanes)
         (equal (fq468-projection-tile-pin 'valid-lanes engine k outs) lanes)
         (equal (fq468-projection-engine-phase engine k outs) 4)
         (equal (fq468-projection-tile-pin 'live engine k outs) 1)
         (not (fq468-projection-scale-flush engine k outs))
         (equal (fq468-projection-tile-pin 'issue engine k outs) (if issue 1 0))
         (equal (fq468-projection-emit-count engine next outs) (+ count (if issue 1 0)))
         ; The physical last comparator reads the unreset row tag even when
         ; the tile is not offering a result. Its value matters on an offer.
         (implies (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1)
                  (equal (fq468-projection-tile-pin 'result-last engine k outs)
                         (if (equal (fq468-projection-tile-pin 'row-3 engine k outs) (1- lanes)) 1 0)))
         (equal (fq468-projection-engine-phase engine next outs)
                (if (and last (fq468-projection-scale-takes-result engine k outs)) 5 4)))))

(defun fq468-projection-emit-window (n k lanes engine outs)
  (if (zp n)
      t
    (and (fq468-projection-emit-window (1- n) k lanes engine outs)
         (fq468-projection-emit-clock lanes engine (+ k (* 2 (1- n))) outs))))

(local (defthm fq468-projection-emit-token-with-an-origin-has-data
  (implies (fq468-projection-scale-token-origin token k n engine tiles outs)
           (iff (cdr token) token))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-token-origin)))))

(defthm fq468-projection-emit-final-slot-is-valid-exactly-when-pending
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs))
           (iff (fq468-projection-scale-valid 3 engine (+ k (* 2 n)) outs)
                (nth 3 (fq468-projection-scale-history n k engine tiles outs))))
  :hints (("Goal"
           :use (fq468-projection-scale-published-slot-follows-the-issue-history
                 fq468-projection-postscale-history-tokens-have-earlier-physical-issues)
           :in-theory (disable fq468-projection-sampled-postscale-follows-the-issue-history
                               fq468-projection-postscale-history-tokens-have-earlier-physical-issues
                               fq468-projection-scale-history fq468-projection-scale-window
                               fq468-projection-scale-captured-stages fq468-projection-scale-token-stages
                               logext nth)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-emit-advance-of-a-full-final-slot-takes-it
  (let ((clock (+ k (* 2 n))))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-emit-clock lanes engine clock outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-ready-clock engine clock outs)
                  (fq468-projection-scale-advance engine clock outs)
                  (nth 3 (fq468-projection-scale-history n k engine tiles outs)))
             (fq468-projection-scale-takes-result engine clock outs)))
  :hints (("Goal" :use fq468-projection-emit-final-slot-is-valid-exactly-when-pending
           :in-theory (e/d (fq468-projection-emit-clock fq468-projection-scale-takes-result
                            fq468-projection-scale-output-clock fq468-projection-scale-ready-clock)
                           (fq468-projection-scale-history fq468-projection-scale-window))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-exits-are-retirements-at-one-clock
  (let* ((clock (+ k (* 2 n)))
         (slots (fq468-projection-scale-history n k engine tiles outs))
         (exits (fq468-projection-scale-exit-events
                 slots (fq468-projection-scale-advance engine clock outs)
                 (fq468-projection-scale-flush engine clock outs)
                 (fq468-projection-scale-takes-result engine clock outs))))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-emit-clock lanes engine clock outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-ready-clock engine clock outs))
             (equal (fq468-projection-scale-event-tokens exits)
                    (fq468-projection-scale-retired-tokens exits))))
  :hints (("Goal" :use fq468-projection-emit-advance-of-a-full-final-slot-takes-it
           :in-theory (e/d (fq468-projection-emit-clock fq468-projection-scale-exit-events)
                           (fq468-projection-scale-history fq468-projection-scale-window nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-emit-retired-tokens-of-append
  (equal (fq468-projection-scale-retired-tokens (append a b))
         (append (fq468-projection-scale-retired-tokens a) (fq468-projection-scale-retired-tokens b))))

(local (defthm fq468-projection-emit-event-tokens-of-append
  (equal (fq468-projection-scale-event-tokens (append a b))
         (append (fq468-projection-scale-event-tokens a) (fq468-projection-scale-event-tokens b)))))

(defthm fq468-projection-emit-exits-are-all-retirements
  (let ((events (fq468-projection-scale-events n k engine tiles outs)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-emit-window n k lanes engine outs))
             (equal (fq468-projection-scale-event-tokens events)
                    (fq468-projection-scale-retired-tokens events))))
  :hints (("Goal" :induct (fq468-projection-emit-window n k lanes engine outs)
           :in-theory (disable fq468-projection-scale-history))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-emit-exits-are-retirements-at-one-clock (n (1- n)))))))

(defthm fq468-projection-live-emit-retires-the-ordered-prefix-of-admitted-tokens
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs)
                (fq468-projection-scale-retirement-window n k engine outs)
                (fq468-projection-emit-window n k lanes engine outs))
           (equal (append (fq468-projection-scale-retired-tokens
                           (fq468-projection-scale-events n k engine tiles outs))
                          (fq468-projection-scale-pending (fq468-projection-scale-history n k engine tiles outs)))
                  (fq468-projection-scale-admissions n k engine tiles outs)))
  :hints (("Goal" :use fq468-projection-scale-accounts-for-every-admitted-token-in-order
           :in-theory (disable fq468-projection-scale-events fq468-projection-scale-history
                               fq468-projection-scale-admissions fq468-projection-scale-window
                               fq468-projection-emit-window fq468-projection-scale-retirement-window)
           :do-not-induct t))
  :rule-classes nil)
