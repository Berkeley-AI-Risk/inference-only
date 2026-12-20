(in-package "SV")

(include-book "uart-rx-parser-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-rx-released-reset-algebra
     :svtv fq468-uart-rx-pad-ports :svtv-spec fq468-uart-rx-pad-spec
     :input-vars (rst-after) :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-timer next-ordinal next-shift next-byte next-valid next-meta next-sync)
     :concl (equal (list next-phase next-timer next-ordinal next-shift next-byte next-valid next-meta next-sync)
                   '(0 0 0 0 0 0 1 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-rx-starts-idle-with-reset-released-after-the-rise
     :svtv-spec-thmname fq565-uart-rx-released-reset-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-request-prefix-released-reset-algebra
     :svtv fq468-uart-request-prefix-ports :svtv-spec fq468-uart-request-prefix-spec
     :input-vars (rst-after) :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0))
     :unsigned-byte-hyps t
     :output-vars (next-index next-crc next-opcode next-low next-high)
     :concl (equal (list next-index next-crc next-opcode next-low next-high) '(0 0 0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-request-is-empty-with-reset-released-after-the-rise
     :svtv-spec-thmname fq565-uart-request-prefix-released-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))
