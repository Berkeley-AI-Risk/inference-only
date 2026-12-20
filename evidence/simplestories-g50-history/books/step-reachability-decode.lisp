(in-package "SV")

(include-book "step-reachability-ports" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Narrow endpoint checks. Do not require idle phase, matching prefixes,
; replay, or a particular value of last_hidden_valid_q at a transfer.
(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq676-transfer-decode
     :svtv fq676-step-ports :svtv-spec fq676-step-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase fail locked upstream child append-valid step-valid clear-low
                     matching hidden committed tape)
     :unsigned-byte-hyps t :output-vars (step-take)
     :concl (equal step-take
                   (if (and (equal phase 0) (equal fail 0) (equal locked 1)
                            (equal upstream 0) (equal child 0)
                            (equal append-valid 0) (equal step-valid 1) (equal clear-low 0)
                            (< 0 tape) (<= tape 2048) (equal matching 1)
                            (or (< committed tape) (equal hidden 1)))
                       1 0))
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq676-g50-actual-step-transfer-decode
     :svtv-spec-thmname fq676-transfer-decode :eliminate-override-vars :all :rule-classes nil))
 ; Leave the lock, watchdog and public protocol fault logic connected.
 ; The transfer gate does not test the private protocol fault.
 (make-event
  '(def-svtv-generalized-thm fq676-replay-entry-decode
     :svtv fq676-step-ports :svtv-spec fq676-step-spec
     :input-vars () :spec-override-vars ()
     :override-vars (private-fault committed tape)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (phase 0) (owner 0) (fail 0)
                             (locked 1) (upstream 0) (child 0)
                             (append-valid 0) (step-valid 1) (matching 1))
     :unsigned-byte-hyps t :hyp (and (< committed tape) (<= tape 2048))
     :output-vars (step-take need-replay next-phase next-fail next-position next-tape)
     :concl (and (equal step-take 1) (equal need-replay 1)
                 (equal next-phase (if (equal private-fault 0) 1 31))
                 (equal next-fail private-fault)
                 (equal next-position committed) (equal next-tape tape))
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq676-g50-replay-entry-or-private-protocol-failure
     :svtv-spec-thmname fq676-replay-entry-decode :eliminate-override-vars :all :rule-classes nil)))
