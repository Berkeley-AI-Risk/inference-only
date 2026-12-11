(in-package "SV")
(include-book "source-pre-head-iterative-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-divider-ports-proof"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-root-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-divider-handshake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-root-handshake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-a-released-divider-clock-with-a-matching-operand-at-issue-advances-without-fault
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car (s14-progress-decode pc pos)) 9)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (not (equal d 0))
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (implies (equal age 2)
                    (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
                         (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d))))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold))
           (implies (< age 127)
             (and (equal (s03-pre-head-saved-cursor next) after)
                  (s14-progress-domain after))))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-divider-step-advances-the-mathematical-slot-with-only-the-issue-operands-fixed
                 stories260k-fit03-the-canonical-physical-divider-is-ready-at-issue-and-valid-without-fault-at-retirement
                 (:instance s03-the-final-divider-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins))
                 s03-a-released-quiet-iterative-clock-before-retirement-advances-only-the-slot-age)
           :in-theory (union-theories '(member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-released-root-clock-with-a-matching-operand-at-issue-advances-without-fault
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car (s14-progress-decode pc pos)) 11)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age rad cold))
                  (implies (equal age 2)
                    (equal (4vec-concat 45 (s03-head-contact "arg0" pre) 0) rad)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) rad cold))
           (implies (< age 127)
             (and (equal (s03-pre-head-saved-cursor next) after)
                  (s14-progress-domain after))))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-root-step-advances-the-mathematical-slot-with-only-the-issue-operand-fixed
                 stories260k-fit03-the-canonical-physical-root-is-ready-at-issue-and-valid-without-fault-at-retirement
                 (:instance s03-the-final-root-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins))
                 s03-a-released-quiet-iterative-clock-before-retirement-advances-only-the-slot-age)
           :in-theory (union-theories '(member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
