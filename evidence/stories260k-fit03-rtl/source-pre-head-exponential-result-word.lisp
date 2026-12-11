(in-package "SV")
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-measured-simple-value-pipeline-reads-the-exponential-response-contact
  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
         (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
               (s03-head-contact "op" pre) (s03-head-contact "arg0" pre)
               (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
               (s03-head-contact "arg3" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "exp_value" pre) (s03-head-contact "simple_value" pre)))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-inputs
                              s260-pipeline-input-fields s260-pipeline-output-fields s260-child-paths)))))

(local (defthmd s03-the-defined-exponential-response-is-already-the-zero-extended-simple-value
  (implies (unsigned-byte-p 31 value)
    (and (equal (loghead 64 (s260-fast-reference :lut a b c d weight value)) value)
         (s260-fast-needed-p :lut a b c d weight value)
         (unsigned-byte-p 64 value)))
  :hints (("Goal"
           :in-theory (enable s260-fast-reference s260-fast-needed-p acl2::loghead-identity
                              bitops::unsigned-byte-p-incr)
           :do-not-induct t))))

(defthmd s03-the-physical-exponential-issue-saves-the-defined-reference-word
  (b* (((mv next issue &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (equal (s03-head-contact "op" issue) 2)
                  (equal (s03-head-contact "issue" issue) 1)
                  (equal (s03-head-contact "multiply" issue) 0)
                  (equal (s03-head-contact "exp_value" issue) value)
                  (unsigned-byte-p 31 value))
      (and (equal (s03-saved-simple-alu-word next) value) (unsigned-byte-p 64 value))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-simple-value-pipeline-reads-the-exponential-response-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance stories260k-fit03-a-measured-simple-alu-issue-saves-the-reference-value-using-only-the-selected-operands
                            (pins pin) (code 2) (exp value)
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (stale (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge
                                     (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(s03-the-defined-exponential-response-is-already-the-zero-extended-simple-value
                                        cons-equal (:e nth) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-an-exponential-retirement-reads-the-saved-simple-result
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (word (s03-saved-simple-alu-word prior)))
    (implies (and (equal (s03-head-contact "op" pre) 2) (unsigned-byte-p 64 word))
      (equal (s03-head-contact "result" pre) word)))
  :hints (("Goal"
           :use ((:instance s03-the-pre-edge-simple-port-is-the-actual-saved-word (pins pin))
                 (:instance stories260k-fit03-the-measured-pre-head-simple-result-selects-the-saved-alu-word
                            (pins pin) (code 2)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge
                                   (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact cons-equal car-cons cdr-cons
                                        (:e s260-pipeline-inputs) (:e s260-pipeline-outputs)
                                        (:e endp) (:e member-equal) (:e svar) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
