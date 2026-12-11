(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-encoded-simple-result-fits-the-physical-bus
  (unsigned-byte-p 64 (loghead 64 value))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd s03-the-measured-simple-issue-inputs-are-the-selected-core-contacts
  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
         (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
               (s03-head-contact "op" pre) (s03-head-contact "arg0" pre)
               (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
               (s03-head-contact "arg3" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "exp_value" pre) (s03-head-contact "simple_value" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-inputs
                                     s260-pipeline-input-fields s260-pipeline-output-fields s260-child-paths)))))

(local (defthmd s03-the-measured-result-mux-inputs-and-output-are-named-core-contacts
  (and (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
              (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
                    (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
                    (s03-head-contact "simple_value" pre)))
       (equal (s03-measured-paths (s260-pipeline-outputs :result) pre)
              (list (s03-head-contact "result" pre))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-inputs
                                     s260-pipeline-input-fields s260-pipeline-output-fields
                                     s260-pipeline-outputs s260-child-paths)))))

(local (defthmd s03-the-first-simple-issue-clock-saves-the-reference-of-the-measured-arguments
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (op (nth code *s14-operation-order*))
       (a (s03-head-contact "arg0" pre))
       (b (s03-head-contact "arg1" pre))
       (c (s03-head-contact "arg2" pre))
       (d (s03-head-contact "arg3" pre))
       (w10 (s03-head-contact "weight_q" pre))
       (exp (s03-head-contact "exp_value" pre))
       (value (loghead 64 (s260-fast-reference op a b c d w10 exp))))
    (implies (and (unsigned-byte-p 4 code) (equal (s03-head-contact "op" pre) code)
                  (equal (s03-head-contact "issue" pre) 1) (equal (s03-head-contact "multiply" pre) 0)
                  (s260-fast-needed-p op a b c d w10 exp))
      (and (equal (s03-saved-simple-alu-word next) value) (unsigned-byte-p 64 value))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-simple-issue-inputs-are-the-selected-core-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance stories260k-fit03-a-measured-simple-alu-issue-saves-the-reference-value-using-only-the-selected-operands
                            (pins pin) (stale (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(s03-the-encoded-simple-result-fits-the-physical-bus)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-measured-simple-op-selects-the-defined-saved-word-on-the-result-bus
  (let* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
         (word (s03-saved-simple-alu-word prior))
         (code (s03-head-contact "op" pre)))
    (implies (and (unsigned-byte-p 4 code) (unsigned-byte-p 64 word)
                  (member-equal code '(0 1 2 3 4 8 10 12 13)))
      (equal (s03-head-contact "result" pre) word)))
  :hints (("Goal"
           :use ((:instance s03-the-measured-result-mux-inputs-and-output-are-named-core-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-pre-edge-simple-port-is-the-actual-saved-word (pins pin))
                 (:instance stories260k-fit03-the-measured-pre-head-simple-result-selects-the-saved-alu-word
                            (pins pin)
                            (code (s03-head-contact "op" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(cons-equal) (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-simple-pre-head-slot-retires-the-result-of-its-measured-issue-arguments
  (b* (((mv issued issue &) (s03-work-edge (s03-source-edge-environment prior issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (op (nth code *s14-operation-order*))
       (a (s03-head-contact "arg0" issue))
       (b (s03-head-contact "arg1" issue))
       (c (s03-head-contact "arg2" issue))
       (d (s03-head-contact "arg3" issue))
       (w10 (s03-head-contact "weight_q" issue))
       (exp (s03-head-contact "exp_value" issue)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor) (< pc 98)
                  (member-equal code '(0 1 2 3 4 8 10 12 13)) (not (equal code 2))
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0)
                  (s260-fast-needed-p op a b c d w10 exp))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement)
                  (loghead 64 (s260-fast-reference op a b c d w10 exp))))))
  :hints (("Goal"
           :use ((:instance s03-the-first-simple-issue-clock-saves-the-reference-of-the-measured-arguments
                            (pin issue-pin) (code (car (s14-progress-decode pc pos))))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins issue-pin))
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin issue-pin) (age 2))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin issue-pin) (age 2))
                 (:instance stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
                            (age 3) (pins hold-pins)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                 (:instance stories260k-fit03-a-prefix-without-another-measured-issue-preserves-the-saved-simple-result
                            (pins hold-pins)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin retire-pin) (age 7)
                            (prior (s03-service-state-after-pins hold-pins
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pin common))) common)))
                 (:instance s03-a-measured-simple-op-selects-the-defined-saved-word-on-the-result-bus
                            (pin retire-pin)
                            (prior (s03-service-state-after-pins hold-pins
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pin common))) common))))
           :in-theory (union-theories '(member-equal (:e natp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
