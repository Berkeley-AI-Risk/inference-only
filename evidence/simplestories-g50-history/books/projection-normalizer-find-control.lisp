(in-package "SV")

(include-book "projection-normalizer-find-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-shift" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-empty-shifter-ready-algebra
     :svtv fq468-projection-normalizer-shift-operation :svtv-spec fq468-projection-normalizer-shift-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((mode 0) (old-response 0) (rst0 1) (clear0 0))
     :unsigned-byte-hyps t :output-vars (ready)
     :concl (equal ready 1)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-idle-shifter-is-ready-without-an-offer
     :svtv-spec-thmname fq468-projection-normalizer-empty-shifter-ready-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-accepted-shift-algebra
     :svtv fq468-projection-normalizer-find-clock :svtv-spec fq468-projection-normalizer-find-clock-spec
     :input-vars () :spec-override-vars () :override-vars (phase cycles record rows scan candidate all-fit)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0) (shift-ready 1))
     :unsigned-byte-hyps t
     :output-vars (request-valid request-raw request-shift next-phase next-client
                   next-rows next-scan next-candidate next-all-fit)
     :hyp (and (< cycles 1999999) (member-equal phase '(5 8)))
     :concl (and (equal request-valid 1) (equal request-raw (loghead 50 record))
                 (equal request-shift (loghead 9 (- (logext 8 candidate) (logext 8 (logtail 50 record)))))
                 (equal next-phase 6) (equal next-client (if (equal phase 5) 0 1))
                 (equal next-rows rows) (equal next-scan scan)
                 (equal next-candidate candidate) (equal next-all-fit all-fit))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-accepted-shift-saves-the-client-and-holds-the-scan
     :svtv-spec-thmname fq468-projection-normalizer-accepted-shift-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-pending-response-algebra
     :svtv fq468-projection-normalizer-find-clock :svtv-spec fq468-projection-normalizer-find-clock-spec
     :input-vars () :spec-override-vars () :override-vars (cycles rows scan candidate all-fit client)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0) (phase 6) (response 0))
     :unsigned-byte-hyps t :output-vars (response-ready next-phase next-rows next-scan next-candidate
                                        next-all-fit next-client next-fault)
     :hyp (< cycles 1999999)
     :concl (and (equal response-ready 1) (equal next-phase 6)
                 (equal next-rows rows) (equal next-scan scan) (equal next-candidate candidate)
                 (equal next-all-fit all-fit) (equal next-client client) (equal next-fault 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wait-holds-the-scan-before-a-valid-response
     :svtv-spec-thmname fq468-projection-normalizer-pending-response-algebra
     :eliminate-override-vars :all :rule-classes nil)))
