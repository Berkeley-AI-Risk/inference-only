(in-package "SV")

(include-book "projection-normalizer-fit-record" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defmacro fq468-define-projection-normalizer-quiet-ram ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer."))
    `(defsvtv$ fq468-projection-normalizer-quiet-ram :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "input_valid_i") valid :cond valid-c :output valid-seen)
                     (,(concatenate 'string path "record_mem_q") memory :cond memory-c :output memory-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string path "record_mem_q") next-memory)))))))

(fq468-define-projection-normalizer-quiet-ram)

(local (defthm fq468-projection-quiet-memory-already-has-its-physical-width
  (implies (and (unsigned-byte-p 39556 hi) (unsigned-byte-p 39556 lo))
           (equal (4vec-concat 39556 (4vec hi lo) 0) (4vec hi lo)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower
                                    2vec-p 2vec->val acl2::loghead-identity)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-quiet-ram-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-quiet-ram fq468-projection-normalizer-quiet-ram-data
     :svtv-spec fq468-projection-normalizer-quiet-ram-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-no-input-keeps-the-ram-algebra
     :svtv fq468-projection-normalizer-quiet-ram
     :svtv-spec fq468-projection-normalizer-quiet-ram-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((valid 0) (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :lemma-defthm defthm
     :lemma-args (:hints (("Goal"
       :in-theory (e/d (svtv-run fq468-projection-normalizer-quiet-ram
                        svex-alist-eval-for-symbolic svex-alist-eval svex-eval svexlist-eval
                        svex-apply svex-env-lookup 4vec-?* 3vec-?*)
                       (svtv-run-normalize-irrelevant-inputs unsigned-byte-p))
       :do-not-induct t)))
     :output-vars (next-memory)
     :output-parts ((4vec-part-select (* 58 (- 681 slot)) 58 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (unsigned-byte-p 39556 hi) (unsigned-byte-p 39556 lo)
               (unsigned-byte-p 10 slot) (< slot 682)
               (integerp (4vec-part-select (* 58 (- 681 slot)) 58 (4vec hi lo))))
     :concl (equal (4vec-part-select (* 58 (- 681 slot)) 58 next-memory)
                   (4vec-part-select (* 58 (- 681 slot)) 58 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-holds-a-known-slot-with-no-input-valid
     :svtv-spec-thmname fq468-projection-normalizer-no-input-keeps-the-ram-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(local (defthm fq468-projection-quiet-record-memory-rails-fit-their-width
  (let ((mem (fq468-projection-record-ram-pin 'memory-seen k outs)))
    (and (unsigned-byte-p 39556 (4vec->upper mem))
         (unsigned-byte-p 39556 (4vec->lower mem))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-record-ram-fsm-output-map
                            4vec-concat 2vec-p 2vec->val)
                           (lhs-eval-zx unsigned-byte-p nth))))))

(local (defthm fq468-projection-quiet-record-memory-rails-reconstruct-their-probe
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
               (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defthm fq468-g50-projection-fit-clock-preserves-a-known-record
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (unsigned-byte-p 10 slot) (< slot 682)
                  (integerp (fq468-projection-record-slot slot k outs)))
             (equal (fq468-projection-record-slot slot (+ 2 k) outs)
                    (fq468-projection-record-slot slot k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-normalizer-holds-a-known-slot-with-no-input-valid
                    (base-cycle k) (base-cycle+2 (+ 2 k))
                    (hi (4vec->upper (fq468-projection-record-ram-pin 'memory-seen k (fq468-outputs envs initst))))
                    (lo (4vec->lower (fq468-projection-record-ram-pin 'memory-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-projection-quiet-record-memory-rails-fit-their-width
                    (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-record-slot
                            fq468-projection-fit-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-quiet-ram-fsm-output-map
                            fq468-projection-normalizer-record-ram-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p 4vec->upper 4vec->lower 4vec-part-select
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-projection-quiet-record-memory-rails-fit-their-width))
           :do-not-induct t))
  :rule-classes nil)
