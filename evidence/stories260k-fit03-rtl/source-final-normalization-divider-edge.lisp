(in-package "SV")
(include-book "source-final-normalization-divider-ports-proof"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-divider-handshake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-final-divider-idle-and-ready-state-typed-input-includes-the-fixed-width-numerator
  (implies (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
    (unsigned-byte-p 64 x))
  :hints (("Goal" :in-theory (enable s14-div-idle-inputsp)))))

(local (defthmd s03-measured-final-divider-gates-and-fitting-operands-advance-the-engine-with-quiet-faults
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (unsigned-byte-p 7 age) (equal (car pins) 1)
                  (equal (s03-head-contact "pc" pre) 96)
                  (equal (s03-head-contact "op" pre) 9)
                  (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
                  (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold)))))
  :hints (("Goal"
           :use (s03-the-final-divider-idle-and-ready-state-typed-input-includes-the-fixed-width-numerator
                 s03-the-issued-final-divider-operands-are-the-fitted-bus-encodings
                 stories260k-fit03-a-released-divider-step-advances-the-mathematical-slot-with-only-the-issue-operands-fixed
                 stories260k-fit03-the-canonical-physical-divider-is-ready-at-issue-and-valid-without-fault-at-retirement
                 (:instance s03-the-final-divider-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
                            (env (s03-source-edge-environment prior pins common))))
           :cases ((equal age 2) (equal age 127))
           :in-theory (union-theories '(posp (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-final-divider-edge-preserves-its-operands-and-advances-the-engine-and-physical-cursor
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 96 age lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 96 age lane pos))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected)
           (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold)))))
  :hints (("Goal"
           :use (s03-the-final-divider-idle-and-ready-state-typed-input-includes-the-fixed-width-numerator
                 s03-the-released-final-divider-pre-edge-decodes-the-exact-input-gates
                 s03-measured-final-divider-gates-and-fitting-operands-advance-the-engine-with-quiet-faults
                 s03-the-final-divider-keeps-the-operand-words-in-the-match-relation
                 stories260k-fit03-released-final-normalization-advances-the-actual-lane-and-slot-age-with-quiet-fault-checks)
           :in-theory (union-theories '(nth car-cons cdr-cons (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
