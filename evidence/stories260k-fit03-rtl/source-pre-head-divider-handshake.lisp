(in-package "SV")
(include-book "source-pre-head-iterative-operation-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-iterative-divider-response-starts-with-the-physical-ready-output
  (equal (car (s03-iterative-pre (s03-iterative-response-port-paths :divider) env))
         (car (s03-iterative-pre (s260-engine-ready-path :divider) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-pre (:e s03-iterative-low-equations)
                                        (:e s03-iterative-response-port-paths) (:e s260-engine-ready-path)
                                        svexlist-eval-of-cons car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-divider-parent-contacts-project-ready-valid-and-fault
  (let ((outputs (s03-measured-paths (s03-core-iterative-return-paths :divider) pre)))
    (and (equal (car outputs) (s03-head-contact "div_ready" pre))
         (equal (car (cdr outputs)) (s03-head-contact "div_valid" pre))
         (equal (nth 2 (cdr outputs)) (s03-head-contact "div_fault" pre))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact (:e s03-core-iterative-return-paths) nth)))))

(defthm stories260k-fit03-the-canonical-physical-divider-is-ready-at-issue-and-valid-without-fault-at-retirement
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (unsigned-byte-p 7 age) (equal (car pins) 1)
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (not (equal d 0))
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (implies (equal age 2)
                    (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
                         (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d))))
      (and (implies (equal age 2) (equal (s03-head-contact "div_ready" pre) 1))
           (implies (equal age 127)
             (and (equal (s03-head-contact "div_valid" pre) 1)
                  (equal (s03-head-contact "div_fault" pre) 0))))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-divider-step-advances-the-mathematical-slot-with-only-the-issue-operands-fixed
                 stories260k-fit03-the-released-divider-retirement-exposes-the-fresh-rounded-quotient-for-a-nonzero-divisor
                 (:instance s03-the-iterative-divider-response-starts-with-the-physical-ready-output
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-measured-divider-parent-contacts-project-ready-valid-and-fault
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-core-divider-and-root-responses-are-the-actual-child-engine-outputs
                            (engine :divider) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(member-equal (:e equal) (:e <) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
