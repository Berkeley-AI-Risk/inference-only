(in-package "SV")

(include-book "shell-prefix-admission-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(make-event
 '(def-svtv-generalized-thm fq468-shell-invalid-public-prefix-command-fault-algebra
    :svtv fq468-shell-prefix-admission-ports :svtv-spec fq468-shell-prefix-admission-spec
    :input-vars () :spec-override-vars () :override-vars (step token)
    :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                            (clear-low 0) (clear-rise 0) (append 1))
    :unsigned-byte-hyps t
    :hyp (or (equal step 1) (<= 4019 token))
    :output-vars (next-phase next-fail)
    :concl (and (equal next-phase 31) (equal next-fail 1))))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-conflicting-or-out-of-vocabulary-public-command-latches-shell-fault
    :svtv-spec-thmname fq468-shell-invalid-public-prefix-command-fault-algebra
    :eliminate-override-vars :all :rule-classes nil))

(make-event
 '(def-svtv-generalized-thm fq468-shell-service-fault-priority-algebra
    :svtv fq468-shell-prefix-admission-ports :svtv-spec fq468-shell-prefix-admission-spec
    :input-vars () :spec-override-vars () :override-vars (upstream child lock-fault watchdog private-fault)
    :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1))
    :unsigned-byte-hyps t
    :hyp (or (equal upstream 1) (equal child 1) (equal lock-fault 1)
             (equal watchdog 1) (equal private-fault 1))
    :output-vars (next-phase next-fail)
    :concl (and (equal next-phase 31) (equal next-fail 1))))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-physical-service-and-watchdog-faults-take-shell-priority
    :svtv-spec-thmname fq468-shell-service-fault-priority-algebra
    :eliminate-override-vars :all :rule-classes nil))

(make-event
 '(def-svtv-generalized-thm fq468-shell-sticky-fault-survives-clear-algebra
    :svtv fq468-shell-prefix-admission-ports :svtv-spec fq468-shell-prefix-admission-spec
    :input-vars () :spec-override-vars () :override-vars (clear-low clear-rise)
    :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (fail 1))
    :unsigned-byte-hyps t :output-vars (append-ready step-ready next-fail)
    :concl (and (equal append-ready 0) (equal step-ready 0) (equal next-fail 1))))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-latched-shell-fault-stays-closed-through-clear-and-commands
    :svtv-spec-thmname fq468-shell-sticky-fault-survives-clear-algebra
    :eliminate-override-vars :all :rule-classes nil))
