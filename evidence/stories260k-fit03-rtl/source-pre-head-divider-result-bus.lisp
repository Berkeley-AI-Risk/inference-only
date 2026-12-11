(in-package "SV")
(include-book "source-pre-head-iterative-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defthmd s03-the-divider-rounded-word-fits-its-64-bit-port
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (unsigned-byte-p 64 (s14-div-signed-result x d digits)))
  :hints (("Goal" :in-theory (enable s14-div-signed-result acl2::rmq-div-rounded)))))

(local (defthmd s03-the-native-divider-answer-has-one-defined-64-bit-result-word
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (unsigned-byte-p 64 (nth 9 (s14-div-slot-state 127 x d cold))))
  :hints (("Goal"
           :use ((:instance s03-the-divider-rounded-word-fits-its-64-bit-port
                            (digits (s14-div-digits 64 (s14-div-magnitude x) d))))
           :in-theory (e/d (s14-div-slot-state s14-div-answer)
                           (s14-div-signed-result s14-div-digits s14-div-magnitude unsigned-byte-p))
           :do-not-induct t))))

(local (defthmd s03-the-measured-divider-response-word-is-the-quotient-contact
  (equal (nth 1 (cdr (s03-measured-paths (s03-core-iterative-return-paths :divider) pre)))
         (s03-head-contact "quotient" pre))
  :hints (("Goal"
           :in-theory (enable s03-head-contact s03-measured-paths (:e s03-core-iterative-return-paths))))))

(local (defthmd s03-a-terminal-divider-quotient-is-a-defined-64-bit-source-word
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (and (equal (car pins) 1)
                  (unsigned-byte-p 64 x) (unsigned-byte-p 64 d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state 127 x d cold)))
      (unsigned-byte-p 64 (s03-head-contact "quotient" pre))))
  :hints (("Goal"
           :use ((:instance s03-the-parent-result-valid-word-and-fault-are-the-saved-child-response-fields (engine :divider))
                 (:instance s03-the-measured-divider-response-word-is-the-quotient-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 s03-the-native-divider-answer-has-one-defined-64-bit-result-word)
           :in-theory (union-theories '(acl2::nth-of-nthcdr member-equal (:e equal)
                                        (:e binary-+) (:e nfix) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-result-mux-receives-the-measured-divider-operand-and-opcode
  (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
         (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
               (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
               (s03-head-contact "simple_value" pre)))
  :hints (("Goal"
           :in-theory (enable s03-head-contact s03-measured-paths (:e s260-pipeline-inputs))))))

(local (defthmd s03-a-defined-64-bit-quotient-is-recovered-by-encoding-its-signed-value
  (implies (unsigned-byte-p 64 word)
    (equal (loghead 64 (logext 64 word)) word))
  :hints (("Goal" :in-theory (enable bitops::cancel-logext-under-loghead acl2::loghead-identity)))))

(defthm stories260k-fit03-the-selected-divider-retirement-result-bus-carries-the-reference-quotient-bits
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (equal (car pins) 1) (equal (s03-head-contact "op" pre) 9)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (not (equal d 0)) (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state 127 x d cold)))
      (equal (s03-head-contact "result" pre)
             (loghead 64 (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-divider-retirement-exposes-the-fresh-rounded-quotient-for-a-nonzero-divisor
                 (:instance s03-a-terminal-divider-quotient-is-a-defined-64-bit-source-word
                            (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
                 (:instance s03-the-measured-divider-response-word-is-the-quotient-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-result-mux-receives-the-measured-divider-operand-and-opcode
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-result-bus-selects-the-live-divider-or-root-response
                            (env (s03-source-edge-environment prior pins common)) (op 9)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (simple (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-a-defined-64-bit-quotient-is-recovered-by-encoding-its-signed-value
                            (word (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-pipeline-outputs)
                                        s14-div-idle-inputsp
                                        (:e bitp) (:e svar) (:e equal) (:e member-equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
