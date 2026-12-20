(in-package "SV")

(include-book "terminal-final-rms-input-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-relay-memory-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-final-rms-disabled-store (view spec algebra name write)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv ,view :svtv-spec ,spec
         :input-vars () :spec-override-vars () :override-vars ()
         :override-var-bindings ((,write 0) (memory (4vec hi lo)))
         :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
         :output-parts ((4vec-part-select (* 16 (- 255 watched)) 16 next-memory))
         :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
         :hyp (and (unsigned-byte-p 8 watched) (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
                   (integerp (4vec-part-select (* 16 (- 255 watched)) 16 (4vec hi lo))))
         :concl (equal (4vec-part-select (* 16 (- 255 watched)) 16 next-memory)
                       (4vec-part-select (* 16 (- 255 watched)) 16 (4vec hi lo)))))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra :eliminate-override-vars :all
         :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-final-rms-disabled-store
  fq468-final-rms-relay-memory fq468-final-rms-relay-memory-spec
  fq468-layer-five-source-hold-algebra fq468-g50-layer-five-source-keeps-a-known-word-without-a-write write)
 (fq468-prove-final-rms-disabled-store
  fq468-final-rms-vector-ram fq468-final-rms-vector-ram-spec
  fq468-final-rms-vector-hold-algebra fq468-g50-final-rms-vector-keeps-a-known-word-without-a-write write))

(defund fq468-g50-layer-five-cell (row k outs)
  (4vec-part-select (* 16 (- 255 row)) 16
                    (fq468-projection-tile-pin 'memory-seen (fq468-final-rms-relay-memory-fsm-output-map) k outs)))

(defund fq468-g50-final-rms-relay-clock (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-final-rms-relay-memory-fsm-constraints)
                                               (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))

(defund fq468-g50-final-rms-vector-clock (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-final-rms-vector-ram-fsm-constraints)
                                               (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))

(local
 (defthm fq468-final-rms-memory-samples-are-their-observed-rails
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local
 (defthm fq468-final-rms-memory-rails-fit-the-packed-arrays
   (let ((layer-five (fq468-projection-tile-pin 'memory-seen (fq468-final-rms-relay-memory-fsm-output-map) k outs))
         (vector (fq468-projection-tile-pin 'memory-seen (fq468-final-rms-vector-ram-fsm-output-map) k outs)))
     (and (unsigned-byte-p 4096 (4vec->upper layer-five))
          (unsigned-byte-p 4096 (4vec->lower layer-five))
          (unsigned-byte-p 4096 (4vec->upper vector))
          (unsigned-byte-p 4096 (4vec->lower vector))))
   :hints (("Goal" :in-theory (e/d (fq468-projection-tile-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)
                                  (loghead unsigned-byte-p nth))))
   :rule-classes nil))

(defthm fq468-g50-final-rms-relay-register-reads-the-physical-layer-five-cell
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ram (fq468-final-rms-relay-memory-fsm-output-map))
         (row (fq468-projection-tile-pin 'row-seen ram k outs))
         (word (fq468-g50-layer-five-cell row k outs)))
    (implies (and (fq468-g50-final-rms-relay-clock k envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen ram k outs) 12)
                  (unsigned-byte-p 8 row) (integerp word))
             (equal (fq468-projection-tile-pin 'saved-seen ram (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-memory-rails-fit-the-packed-arrays
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-final-rms-relay-reads-the-layer-five-cell
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-final-rms-relay-clock fq468-g50-layer-five-cell fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-layer-five-cell-holds-outside-layer-capture
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ram (fq468-final-rms-relay-memory-fsm-output-map))
         (phase (fq468-projection-tile-pin 'phase-seen ram k outs))
         (word (fq468-g50-layer-five-cell watched k outs)))
    (implies (and (fq468-g50-final-rms-relay-clock k envs outs)
                  (unsigned-byte-p 5 phase) (not (equal phase 8))
                  (unsigned-byte-p 8 watched) (integerp word))
             (equal (fq468-g50-layer-five-cell watched (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-memory-rails-fit-the-packed-arrays
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-final-rms-relay-closes-writes-outside-layer-results (base-cycle k))
                 (:instance fq468-g50-layer-five-source-keeps-a-known-word-without-a-write
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-final-rms-relay-clock fq468-g50-layer-five-cell fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-vector-cell-holds-through-an-unselected-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ram (fq468-final-rms-vector-ram-fsm-output-map))
         (write (fq468-projection-tile-pin 'write-seen ram k outs))
         (address (fq468-projection-tile-pin 'row-seen ram k outs))
         (word (fq468-g50-final-rms-vector-cell watched k outs)))
    (implies (and (fq468-g50-final-rms-vector-clock k envs outs)
                  (unsigned-byte-p 8 watched) (integerp word)
                  (or (equal write 0)
                      (and (equal write 1) (unsigned-byte-p 8 address)
                           (not (equal address watched)))))
             (equal (fq468-g50-final-rms-vector-cell watched (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-memory-rails-fit-the-packed-arrays
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-final-rms-vector-keeps-a-known-word-without-a-write
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-vector-ram-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-vector-ram-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm))))))
                 (:instance fq468-g50-final-rms-vector-keeps-a-known-unselected-word
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-vector-ram-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-vector-ram-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-final-rms-vector-clock fq468-g50-final-rms-vector-cell
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-vector-register-reads-its-physical-lane
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ram (fq468-final-rms-vector-ram-fsm-output-map))
         (lane (fq468-projection-tile-pin 'lane-seen ram k outs))
         (word (fq468-g50-final-rms-vector-cell lane k outs)))
    (implies (and (fq468-g50-final-rms-vector-clock k envs outs)
                  (equal (fq468-projection-tile-pin 'read-seen ram k outs) 1)
                  (unsigned-byte-p 8 lane) (integerp word))
             (equal (fq468-projection-tile-pin 'next-read ram (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-memory-rails-fit-the-packed-arrays
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-final-rms-vector-read-returns-the-pre-edge-lane
                            (base-cycle k) (base-cycle+2 (+ 2 k))
                            (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-vector-ram-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-final-rms-vector-ram-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-final-rms-vector-clock fq468-g50-final-rms-vector-cell
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil)
