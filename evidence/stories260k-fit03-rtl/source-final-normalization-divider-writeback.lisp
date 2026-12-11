(in-package "SV")
(include-book "source-final-normalization-divider-control-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-divider-result-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-physical-divider-writeback-is-already-a-64-bit-word
  (equal (4vec-concat 64 (loghead 64 output) 0) (loghead 64 output))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity)))))

(defthm stories260k-fit03-the-complete-released-final-divider-slot-writes-the-quotient-of-its-physical-saved-words
  (b* ((before (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before retire-pin common)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (entry (list 1 0 96 0 lane 0 0 0 pos pos))
       (end (list 1 0 97 0 lane 0 0 0 pos pos))
       (result (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 127) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d)
                  (s03-final-divider-scalar-inputs-match-p 0 prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) cold))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 result))
           (equal (s03-head-contact "result" retire) (loghead 64 result))
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-uncancelled-final-divider-prefix-reaches-its-physical-age-and-mathematical-state
                            (age 0) (pins work))
                 (:instance s03-the-released-final-divider-pre-edge-decodes-the-exact-input-gates
                            (age 127) (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance stories260k-fit03-a-released-final-divider-edge-preserves-its-operands-and-advances-the-engine-and-physical-cursor
                            (age 127) (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance stories260k-fit03-the-selected-divider-retirement-result-bus-carries-the-reference-quotient-bits
                            (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance stories260k-fit03-the-final-normalization-scalar-stores-write-the-measured-result-and-frame-other-words
                            (prior (s03-service-state-after-pins work prior common)) (pins retire-pin))
                 (:instance s03-the-physical-divider-writeback-is-already-a-64-bit-word
                            (output (acl2::tp-value :div (list (list :immediate (logext 64 x))
                                                               (list :immediate d))))))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor
                                        s14-div-slot-state member-equal nth posp car-cons cdr-cons cons-equal
                                        (:e natp) (:e bitp) (:e equal) (:e binary-+) (:e <) (:e zp) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
