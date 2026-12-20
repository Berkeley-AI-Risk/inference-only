(in-package "SV")

(include-book "kv-write-data-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-write-command-algebra
     :svtv fq468-kv-write-data-ports :svtv-spec fq468-kv-write-data-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase head word live mapper-valid mapper-direction mapper-reject)
     :unsigned-byte-hyps t :output-vars (address write-valid)
     :hyp (or (equal phase 2) (equal phase 3))
     :concl
     (and (equal address (logapp 2 word head))
          (equal write-valid
                 (if (and (equal phase 2) (equal live 1) (equal mapper-valid 1)
                          (equal mapper-direction 1) (equal mapper-reject 0))
                     1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-write-command-selects-its-address-without-payload-data
     :svtv-spec-thmname fq468-kv-write-command-algebra
     :eliminate-override-vars :all :rule-classes nil)))
