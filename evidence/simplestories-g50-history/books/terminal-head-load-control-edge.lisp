(in-package "SV")

(include-book "terminal-head-job-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-activation-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-head-activation-control-theorem (name algebra bindings outputs conclusion)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-terminal-head-activation :svtv-spec fq468-terminal-head-activation-spec
         :input-vars () :spec-override-vars () :override-vars () :override-var-bindings ,bindings
         :unsigned-byte-hyps t :output-vars ,outputs :concl ,conclusion))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-head-activation-control-theorem
  fq468-g50-head-load-relays-the-projection-ready fq468-head-load-ready-algebra
  ((phase 8) (fault 0) (clear 0) (started 1) (done 0) (receiver-ready 1))
  (head-ready)
  (equal head-ready 1))
 (fq468-head-activation-control-theorem
  fq468-g50-head-load-without-a-valid-offer-cannot-transfer fq468-head-load-no-offer-algebra
  ((phase 8) (fault 0) (clear 0) (valid 0))
  (head-transfer receiver-valid receiver-write)
  (and (equal head-transfer 0) (equal receiver-valid 0) (equal receiver-write 0)))
 (fq468-terminal-head-job-theorem
  fq468-g50-live-head-job-load-is-ready-and-closes-start fq468-head-job-load-ready-algebra
  () ((phase 1) (locked 1) (clear 0) (upstream 0) (fail 0) (stream-fail 0) (engine-fail 0))
  (ready start-ready)
  (and (equal ready 1) (equal start-ready 0)))
 (fq468-terminal-head-job-theorem
  fq468-g50-head-load-without-an-activation-holds-its-index fq468-head-job-load-idle-algebra
  (row) ((phase 1) (start 0) (valid 0) (locked 1) (clear 0) (upstream 0)
         (fail 0) (stream-fail 0) (engine-fail 0) (weight-error 0) (result-error 0)
         (group-error 0) (stream-done 0) (engine-done 0))
  (transfer write next-phase next-fail next-row)
  (and (equal transfer 0) (equal write 0) (equal next-phase 1)
       (equal next-fail 0) (equal next-row row))))
