(in-package "SV")
(include-book "source-pre-head-fast-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-nonissue-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-noniterative-retirement-has-quiet-fault-checks-and-leaves-both-engines-idle
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc 7 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal code '(9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :cases ((equal (car (s14-progress-decode pc pos)) 2))
           :use ((:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (common (s260-source-configuration)) (age 7))
                 (:instance s03-the-measured-exponential-operation-cannot-raise-a-core-fault-without-an-issue
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-a-fast-opcode-other-than-the-exponential-lut-cannot-raise-an-engine-fault
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                            (common (s260-source-configuration)) (age 7) (engine :root))
                 (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                            (common (s260-source-configuration)) (age 7) (engine :divider)))
           :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
