(in-package "SV")

(include-book "projection-tile-contacts-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The accepting edge replaces all three operand registers. The pre-edge
; accumulator and operand registers can still have unknown bits.
(defmacro fq468-prove-projection-first-operands (tile)
  (let* ((stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" (str::natstr tile) "-"))
         (view (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string stem "CONTACTS-SPEC") 'fq468))
         (accepted (intern-in-package-of-symbol (concatenate 'string stem "ACCEPTED-OPERANDS-ALGEBRA") 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string stem "ACCEPTED-COLUMN-INITIALIZES-THE-OPERANDS") 'fq468)))
    `(progn
       (make-event
        '(def-svtv-generalized-thm ,accepted
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (activation weights)
           :override-var-bindings ((kill 0) (begin 0) (accept 1))
           :unsigned-byte-hyps t :output-vars (next-act next-w next-tail)
           :concl (and (equal next-act activation)
                       (equal next-w (loghead 10 weights))
                       (equal next-tail (logtail 10 weights)))))
       (make-event
        '(def-svtv-to-fsm-thm ,step :svtv-spec-thmname ,accepted
           :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-projection-first-operands 0)
 (fq468-prove-projection-first-operands 1)
 (fq468-prove-projection-first-operands 2)
 (fq468-prove-projection-first-operands 3))
