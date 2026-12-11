(in-package "SV")
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scalar-banks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-either-layer-sum-clear-decodes-a-literal-zero-on-arg0
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (member-equal (s03-head-contact "pc" pre) '(2 59))
      (equal (s03-head-contact "arg0" pre) 0)))
  :hints (("Goal" :cases ((equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))) 2))
           :use stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-operand-outputs)
                                        (:e s260-instruction-arguments) (:e svar) (:e natp) (:e <) member-equal
                                        svexlist-eval-of-cons svex-eval-of-quoted (:e svex-kind)
                                        (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-layer-sum-clear-reads-the-measured-simple-alu-inputs
  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
         (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
               (s03-head-contact "op" pre) (s03-head-contact "arg0" pre)
               (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
               (s03-head-contact "arg3" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "exp_value" pre) (s03-head-contact "simple_value" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact (:e s260-pipeline-inputs))))))

(local (defthmd s03-layer-sum-copy-zero-does-not-use-stale-operands
  (and (s260-fast-needed-p (nth 0 *s14-operation-order*) 0 b c d w exp)
       (equal (loghead 64 (s260-fast-reference (nth 0 *s14-operation-order*) 0 b c d w exp)) 0))
  :hints (("Goal" :in-theory (enable s260-fast-needed-p s260-fast-reference acl2::tp-value)))))

(local (defthmd s03-issuing-either-layer-sum-clear-saves-zero-in-the-physical-alu
  (let* ((env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal (s03-head-contact "pc" pre) '(2 59)) (equal (s03-head-contact "op" pre) 0)
                  (equal (s03-head-contact "issue" pre) 1) (equal (s03-head-contact "multiply" pre) 0))
      (equal (s03-saved-simple-alu-word (mv-nth 0 (s03-configured-source-edge prior pins common))) 0)))
  :hints (("Goal"
           :use (s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                 (:instance s03-either-layer-sum-clear-decodes-a-literal-zero-on-arg0
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-layer-sum-clear-reads-the-measured-simple-alu-inputs
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-layer-sum-copy-zero-does-not-use-stale-operands
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (w (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance stories260k-fit03-a-measured-simple-alu-issue-saves-the-reference-value-using-only-the-selected-operands
                            (code 0) (a 0)
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (stale (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-result-and-scalar-port-vectors-read-the-layer-sum-clear-contacts
  (let ((regs (s03-scalar-port-environment t pre)))
    (and (equal (svex-env-lookup "result" regs) (s03-head-contact "result" pre))
         (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
                      (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
                      (s03-head-contact "simple_value" pre)))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              (:e s260-pipeline-inputs) s03-measured-paths s03-head-contact
                              svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-the-layer-sum-writeback-spec-keeps-the-low-forty-eight-result-bits
  (implies (member-equal pc '(2 59))
    (equal (nth 1 (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* (caadr (nth pc *s14-pc-insns*)) 1) env))
           (4vec-concat 48 (svex-env-lookup "result" env) 0)))
  :hints (("Goal" :cases ((equal pc 2))
           :in-theory (enable (:e s14-scalar-write-spec) nth svexlist-eval svex-eval svex-apply)))))

(local (defthmd s03-a-layer-sum-store-writes-held-zero-to-the-physical-sum-register
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (member-equal (s03-head-contact "pc" pre) '(2 59)) (equal (s03-head-contact "op" pre) 0)
                  (equal (s03-head-contact "store" pre) 1) (equal (s03-saved-simple-alu-word prior) 0))
      (equal (nth 1 (s03-saved-scalar-words t next)) 0)))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 s03-the-pre-edge-simple-port-is-the-actual-saved-word
                 (:instance stories260k-fit03-the-measured-pre-head-simple-result-selects-the-saved-alu-word
                            (code 0)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-the-result-and-scalar-port-vectors-read-the-layer-sum-clear-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-layer-sum-writeback-spec-keeps-the-low-forty-eight-result-bits
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (env (s03-scalar-port-environment t (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) (:e natp) natp (:e <) (:e bitp)
                                        (:e s260-pipeline-outputs) (:e 4vec-concat) (:e member-equal)
                                        (:e unsigned-byte-p) member-equal car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-both-layer-normalization-clear-instructions-write-zero-to-the-actual-sum-of-squares
  (b* (((mv & issue &) (s03-work-edge (s03-source-edge-environment prior issue-pin common)))
       (after-issue (mv-nth 0 (s03-configured-source-edge prior issue-pin common)))
       (before-retire (s03-service-state-after-pins hold-pins after-issue common))
       ((mv after-retire retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common))))
    (implies (and (member-equal (s03-head-contact "pc" issue) '(2 59)) (equal (s03-head-contact "op" issue) 0)
                  (equal (s03-head-contact "issue" issue) 1) (equal (s03-head-contact "multiply" issue) 0)
                  (equal (len hold-pins) 4) (s03-no-simple-issue-through-work-pins-p hold-pins after-issue common)
                  (equal (s03-head-contact "pc" retire) (s03-head-contact "pc" issue)) (equal (s03-head-contact "op" retire) 0)
                  (equal (s03-head-contact "store" retire) 1))
      (equal (nth 1 (s03-saved-scalar-words t after-retire)) 0)))
  :hints (("Goal"
           :use ((:instance s03-issuing-either-layer-sum-clear-saves-zero-in-the-physical-alu (pins issue-pin))
                 (:instance stories260k-fit03-a-prefix-without-another-measured-issue-preserves-the-saved-simple-result
                            (pins hold-pins) (prior (mv-nth 0 (s03-configured-source-edge prior issue-pin common))))
                 (:instance s03-a-layer-sum-store-writes-held-zero-to-the-physical-sum-register
                            (pins retire-pin)
                            (prior (s03-service-state-after-pins hold-pins (mv-nth 0 (s03-configured-source-edge prior issue-pin common)) common))))
           :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
