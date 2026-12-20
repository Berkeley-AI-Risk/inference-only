(in-package "SV")

(include-book "projection-scratch-state-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-other-stage-exponent-hold (kind exponent next own-stage)
  (let ((algebra (intern-in-package-of-symbol
                  (concatenate 'string "FQ468-PROJECTION-OTHER-STAGE-" (symbol-name kind) "-EXPONENT-ALGEBRA")
                  'fq468))
        (edge (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-PROJECTION-" (symbol-name kind) "-EXPONENT-HOLDS-IN-OTHER-STAGES")
                'fq468)))
    `(progn
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv fq468-projection-scratch-state :svtv-spec fq468-projection-scratch-state-spec
           :input-vars () :spec-override-vars () :override-vars (phase stage ,exponent)
           :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1))
           :unsigned-byte-hyps t :output-vars (,next)
           :hyp (not ,own-stage)
           :concl (equal ,next ,exponent)))
       (make-event
        '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra
           :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-quiet-exponents-algebra
     :svtv fq468-projection-scratch-state :svtv-spec fq468-projection-scratch-state-spec
     :input-vars () :spec-override-vars () :override-vars (q-exp k-exp v-exp)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (fire 0) (rise-fire 0))
     :unsigned-byte-hyps t :output-vars (next-q-exp next-k-exp next-v-exp)
     :concl (and (equal next-q-exp q-exp) (equal next-k-exp k-exp) (equal next-v-exp v-exp))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-qkv-exponents-hold-without-a-normalizer-transfer
     :svtv-spec-thmname fq468-projection-quiet-exponents-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (fq468-define-projection-other-stage-exponent-hold query q-exp next-q-exp
  (or (and (equal phase 2) (equal stage 1))
      (and (equal phase 3) (equal stage 4))))
 (fq468-define-projection-other-stage-exponent-hold key k-exp next-k-exp
  (or (and (equal phase 2) (equal stage 2))
      (and (equal phase 3) (not (equal stage 4)))))
 (fq468-define-projection-other-stage-exponent-hold value v-exp next-v-exp
  (and (equal phase 2) (equal stage 3))))
