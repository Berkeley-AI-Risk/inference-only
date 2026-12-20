(in-package "SV")

(include-book "terminal-final-rms-memory" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-terminal-capture-memory-is-reconstructed-from-its-rails
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defthm fq468-g50-layer-five-capture-updates-only-the-selected-physical-row
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (map (fq468-final-rms-relay-memory-fsm-output-map))
         (memory (fq468-projection-tile-pin 'memory-seen map k outs))
         (write (fq468-projection-tile-pin 'write-seen map k outs))
         (index (fq468-projection-tile-pin 'wr-seen map k outs))
         (word (fq468-projection-tile-pin 'word-seen map k outs))
         (before (fq468-g50-layer-five-cell row k outs))
         (selected (and (equal write 1) (equal row index))))
    (implies (and (fq468-g50-final-rms-relay-clock k envs outs)
                  (unsigned-byte-p 8 row) (unsigned-byte-p 8 index) (unsigned-byte-p 1 write)
                  (unsigned-byte-p 16 word)
                  (unsigned-byte-p 4096 (4vec->upper memory)) (unsigned-byte-p 4096 (4vec->lower memory))
                  (or selected (integerp before)))
             (equal (fq468-g50-layer-five-cell row (+ 2 k) outs) (if selected word before))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-relay-stores-the-layer-five-result
                   (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-final-rms-relay-preserves-unselected-layer-five-cells
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                     (fq468-final-rms-relay-memory-fsm-output-map) k
                                     (fsm-eval envs initst (g50-candidate-board-fsm)))))
                   (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                     (fq468-final-rms-relay-memory-fsm-output-map) k
                                     (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-final-rms-relay-clock fq468-g50-layer-five-cell
                            fq468-projection-tile-pin unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take 4vec-part-select 4vec 4vec->upper 4vec->lower
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
