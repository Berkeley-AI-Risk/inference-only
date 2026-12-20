(in-package "SV")

(include-book "shell-tape-count-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-healthy-commit-count-algebra
     :svtv fq468-shell-tape-count-ports :svtv-spec fq468-shell-tape-count-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase matching append-valid step-valid extra-row complete winner count)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (owner 0) (fail 0)
                             (locked 1) (upstream 0) (child 0) (lock-fault 0) (watchdog 0)
                             (public-fault 0) (private-fault 0))
     :unsigned-byte-hyps t :output-vars (append generated next-count)
     :concl (implies (equal generated 1)
                     (and (equal append 0)
                          (equal next-count (if (equal extra-row 0) (+ count 1) count))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-generated-tape-count-obeys-the-terminal-row-guard
     :svtv-spec-thmname fq468-shell-healthy-commit-count-algebra
     :eliminate-override-vars :all :rule-classes nil)))
