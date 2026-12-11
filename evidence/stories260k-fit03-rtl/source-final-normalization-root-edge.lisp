(in-package "SV")
(include-book "source-final-normalization-root-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-root-handshake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-final-root-typed-idle-engine-includes-the-45-bit-radicand-bound
  (implies (s14-root-idle-inputsp iter shift remn root value fault radicand)
    (unsigned-byte-p 45 radicand))
  :hints (("Goal" :in-theory (enable s14-root-idle-inputsp)))))

(local (defthmd s03-measured-final-root-gates-and-radicand-advance-the-engine-with-quiet-faults
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (unsigned-byte-p 7 age) (equal (car pins) 1)
                  (equal (s03-head-contact "pc" pre) 93) (equal (s03-head-contact "op" pre) 11)
                  (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
                  (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 11))
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) radicand cold)))))
  :hints (("Goal"
           :use (s03-the-final-root-typed-idle-engine-includes-the-45-bit-radicand-bound
                 s03-the-actual-final-root-issue-port-carries-the-fitted-radicand
                 (:instance stories260k-fit03-a-released-root-step-advances-the-mathematical-slot-with-only-the-issue-operand-fixed
                            (rad radicand))
                 (:instance stories260k-fit03-the-canonical-physical-root-is-ready-at-issue-and-valid-without-fault-at-retirement
                            (rad radicand))
                 (:instance s03-the-final-root-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
                            (env (s03-source-edge-environment prior pins common))))
           :cases ((equal age 2) (equal age 127))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-final-root-edge-preserves-the-radicand-and-advances-the-engine-and-physical-cursor
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 93 age lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 93 age lane pos))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected)
           (s03-final-root-scalar-input-matches-p (1+ age) next radicand)
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) radicand cold)))))
  :hints (("Goal"
           :use (s03-the-final-root-typed-idle-engine-includes-the-45-bit-radicand-bound
                 s03-the-released-final-root-pre-edge-decodes-the-exact-input-gates
                 s03-measured-final-root-gates-and-radicand-advance-the-engine-with-quiet-faults
                 s03-the-final-root-keeps-its-radicand-in-the-match-relation
                 stories260k-fit03-released-final-normalization-advances-the-actual-lane-and-slot-age-with-quiet-fault-checks)
           :in-theory (union-theories '(nth car-cons cdr-cons (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
