(in-package "SV")

(include-book "terminal-rms-capture-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-load-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-source-memory (k outs)
  (fq468-projection-tile-pin 'memory-seen (fq468-head-relay-memory-fsm-output-map) k outs))

(local
 (defthm fq468-head-source-memory-rails-fit
   (let ((memory (fq468-g50-head-source-memory k outs)))
     (and (unsigned-byte-p 4096 (4vec->upper memory))
          (unsigned-byte-p 4096 (4vec->lower memory))))
   :hints (("Goal" :in-theory (enable fq468-g50-head-source-memory
                                     fq468-projection-tile-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)))
   :rule-classes nil))

(local
 (defthm fq468-head-source-memory-rebuilds-from-its-rails
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defthm fq468-g50-head-source-cell-retains-its-word-outside-capture
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-start-shell-fsm-output-map))
         (phase (fq468-projection-tile-pin 'phase-seen shell k outs))
         (word (fq468-g50-head-source-cell row k outs)))
    (implies (and (fq468-g50-head-shell-clock-environment k envs outs)
                  (unsigned-byte-p 5 phase)
                  (not (equal phase 14))
                  (unsigned-byte-p 8 row) (integerp word))
             (equal (fq468-g50-head-source-cell row (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-head-source-memory-rails-fit
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-relay-closes-writes-outside-final-rms-results
                            (base-cycle k))
                 (:instance fq468-g50-head-source-holds-without-a-result-transfer
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-g50-head-source-memory k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower (fq468-g50-head-source-memory k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-head-source-memory fq468-g50-head-source-cell
                            fq468-g50-head-shell-clock-environment
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr fix take 4vec 4vec->upper 4vec->lower 4vec-part-select
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
