(in-package "SV")

(include-book "projection-scratch-state-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-rotary-scratch-cursor-and-exponents-algebra
     :svtv fq468-projection-scratch-state :svtv-spec fq468-projection-scratch-state-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage cursor q-exp k-exp v-exp valid ready fire row last-row exp)
     :override-var-bindings ((phase 3) (reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0) (fault 0)
                             (rise-valid valid) (rise-ready ready) (rise-fire fire)
                             (rise-row row) (rise-last last-row) (rise-exp exp))
     :unsigned-byte-hyps t
     :output-vars (next-cursor next-q-exp next-k-exp next-v-exp)
     :hyp (and (member-equal stage '(4 5))
               (< cursor (if (equal stage 4) 256 128))
               (equal fire (if (and (equal valid 1) (equal ready 1)) 1 0))
               (implies (equal fire 1)
                        (and (equal row cursor)
                             (equal last-row (if (equal cursor (if (equal stage 4) 255 127)) 1 0)))))
     :concl (let ((accepted (equal fire 1)))
              (and (equal next-cursor (if (and accepted (equal last-row 0)) (loghead 10 (+ 1 cursor)) cursor))
                   (equal next-q-exp (if (and accepted (equal stage 4)) exp q-exp))
                   (equal next-k-exp (if (and accepted (equal stage 5)) exp k-exp))
                   (equal next-v-exp v-exp)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-rotary-result-updates-the-scratch-cursor-and-exponent
     :svtv-spec-thmname fq468-rotary-scratch-cursor-and-exponents-algebra
     :eliminate-override-vars :all :rule-classes nil)))
