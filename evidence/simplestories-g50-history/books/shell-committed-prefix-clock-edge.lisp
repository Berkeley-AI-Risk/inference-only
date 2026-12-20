(in-package "SV")

(include-book "terminal-layer-five-shell-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-committed-prefix-clock-algebra
     :svtv fq468-terminal-layer-five-shell-ports :svtv-spec fq468-terminal-layer-five-shell-spec
     :input-vars () :spec-override-vars () :override-vars (phase busy prefixes position committed)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (clear-rise 0)
                             (locked 1) (upstream 0) (child 0) (lock-fault 0) (watchdog 0)
                             (public-fault 0) (private-fault 0) (fail 0))
     :unsigned-byte-hyps t :output-vars (next-committed)
     :concl (equal next-committed
                   (if (and (equal phase 10) (equal busy 0) (equal prefixes 1))
                       (loghead 12 (+ 1 position))
                     committed))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-healthy-shell-updates-the-committed-prefix-only-at-the-layer-five-commit
     :svtv-spec-thmname fq468-shell-committed-prefix-clock-algebra
     :eliminate-override-vars :all :rule-classes nil)))
