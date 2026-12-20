(in-package "SV")

(include-book "kv-stage-memory-write-gate" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-stage-memory-write-disabled-algebra
     :svtv fq468-kv-stage-memory-write-view :svtv-spec fq468-kv-stage-memory-write-spec
     :input-vars () :spec-override-vars () :override-vars (valid ready)
     :unsigned-byte-hyps t :output-vars (write)
     :hyp (or (equal valid 0) (equal ready 0))
     :concl (equal write 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-stage-memory-write-stays-disabled-without-an-acceptance
     :svtv-spec-thmname fq468-kv-stage-memory-write-disabled-algebra
     :eliminate-override-vars :all :rule-classes nil)))
