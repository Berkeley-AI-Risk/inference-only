(in-package "SV")

(include-book "uart-append-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-shell-publication-quiet-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-shell-live-tape-clock k envs outs)
         (equal (fq468-tape-pin 'append-seen k outs) 0)
         (equal (fq468-head-tape-pin 'commit-seen k outs) 0)
         (fq468-shell-publication-quiet-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-shell-publication-count-views-observe-the-same-transfer-pins
   (and (equal (fq468-shell-tape-count-pin 'count-seen k outs) (fq468-tape-pin 'count-seen k outs))
        (equal (fq468-shell-tape-count-pin 'next-count k outs) (fq468-tape-pin 'count-seen k outs))
        (equal (fq468-shell-tape-count-pin 'append k outs) (fq468-tape-pin 'append-seen k outs))
        (equal (fq468-shell-tape-count-pin 'generated k outs) (fq468-head-tape-pin 'commit-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-shell-tape-count-pin fq468-tape-pin fq468-head-tape-pin
                             (:e fq468-shell-tape-count-ports-fsm-output-map)
                             (:e fq468-first-tape-edge-fsm-output-map) (:e fq468-first-tape-spec)
                             (:e fq468-head-tape-edge-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(local
 (defthm fq468-shell-a-live-clock-without-an-admission-keeps-the-tape-count
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-shell-live-tape-clock k envs outs)
                   (equal (fq468-tape-pin 'append-seen k outs) 0)
                   (equal (fq468-head-tape-pin 'commit-seen k outs) 0))
              (equal (fq468-tape-pin 'count-seen (+ 2 k) outs) (fq468-tape-pin 'count-seen k outs))))
   :hints (("Goal"
            :use ((:instance fq468-g50-live-tape-count-grows-only-with-a-physical-write
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-shell-publication-count-views-observe-the-same-transfer-pins
                    (outs (fq468-outputs envs initst)))
                  (:instance fq468-shell-publication-count-views-observe-the-same-transfer-pins
                    (k (+ 2 k)) (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-shell-live-tape-clock fq468-shell-tape-count-pin fq468-clock fq468-outputs
                             (:e fq468-shell-tape-count-ports-fsm-output-map)
                             (:e fq468-shell-tape-count-spec))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p fq468-tape-pin fq468-head-tape-pin
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-live-tape-without-append-or-commit-has-no-publications
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k) (fq468-shell-publication-quiet-window n k envs outs))
             (and (not (fq468-shell-tape-publications n k envs outs))
                  (equal (fq468-tape-pin 'count-seen (+ k (* 2 n)) outs)
                         (fq468-tape-pin 'count-seen k outs)))))
  :hints (("Goal"
           :induct (fq468-shell-publication-quiet-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-live-tape-clock
                               fq468-tape-pin fq468-head-tape-pin fq468-shell-tape-write-token)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-shell-a-live-clock-without-an-admission-keeps-the-tape-count
           :do-not-induct t))
  :rule-classes nil)
