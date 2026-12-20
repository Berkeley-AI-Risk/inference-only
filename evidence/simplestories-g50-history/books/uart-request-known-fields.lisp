(in-package "SV")

(include-book "uart-request-command-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-ordinary-request-fields-known-algebra
     :svtv fq468-uart-step-frame-ports :svtv-spec fq468-uart-step-frame-spec
     :input-vars (rst-low rst-rise rst-after) :spec-override-vars ()
     :override-vars (byte crc opcode token-low token-high)
     :unsigned-byte-hyps t :output-vars (unknown-seen)
     :concl (equal unknown-seen 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-defined-uart-fields-deassert-request-unknown-at-step-or-append
     :svtv-spec-thmname fq468-uart-ordinary-request-fields-known-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-clear-request-fields-known-algebra
     :svtv fq468-uart-clear-frame-ports :svtv-spec fq468-uart-clear-frame-spec
     :input-vars (rst-low rst-rise rst-after) :spec-override-vars ()
     :override-vars (byte crc opcode token-low token-high)
     :unsigned-byte-hyps t :output-vars (unknown-seen)
     :concl (equal unknown-seen 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-defined-uart-fields-deassert-request-unknown-at-clear
     :svtv-spec-thmname fq468-uart-clear-request-fields-known-algebra
     :eliminate-override-vars :all :rule-classes nil)))
