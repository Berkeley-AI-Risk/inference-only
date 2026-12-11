(in-package "SV")
(include-book "source-pre-head-iterative-operation-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-released-divider-slot-clock-p (prior pin common age numerator denominator)
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (and (unsigned-byte-p 7 age) (equal (car pin) 1)
         (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
         (implies (equal age 2)
           (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) numerator)
                (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) denominator))))))

(defun s03-released-divider-slot-prefix-p (pins prior common age numerator denominator)
  (if (endp pins) t
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (and (s03-released-divider-slot-clock-p prior (car pins) common age numerator denominator)
           (s03-released-divider-slot-prefix-p (cdr pins) next common (1+ age) numerator denominator)))))

(local (defthmd s03-the-divider-work-clock-saves-the-configured-source-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
         (mv-nth 0 (s03-configured-source-edge prior pins common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(local (defthmd s03-one-measured-divider-clock-takes-one-canonical-slot-step
  (let ((cold (s14-div-cold iter neg zero divisor shift q remn value fault))
        (next (mv-nth 0 (s03-configured-source-edge prior pin common))))
    (implies (and (s03-released-divider-slot-clock-p prior pin common age numerator denominator)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault numerator denominator)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age numerator denominator cold)))
      (equal (s03-iterative-engine-saved :divider next)
             (s14-div-slot-state (1+ age) numerator denominator cold))))
  :hints (("Goal"
           :use ((:instance s03-the-divider-work-clock-saves-the-configured-source-successor (pins pin))
                 (:instance stories260k-fit03-a-released-divider-step-advances-the-mathematical-slot-with-only-the-issue-operands-fixed
                            (pins pin) (x numerator) (d denominator)))
           :in-theory (union-theories '(s03-released-divider-slot-clock-p) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-one-divider-clock-can-be-counted-in-either-age-or-prefix-length
  (equal (+ (1+ age) (len pins)) (+ age (1+ (len pins))))
  :rule-classes nil))

(defthm stories260k-fit03-the-actual-divider-registers-follow-the-mathematical-slot-through-any-released-prefix
  (let ((cold (s14-div-cold iter neg zero divisor shift q remn value fault))
        (next (s03-service-state-after-pins pins prior common)))
    (implies (and (natp age) (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault numerator denominator)
                  (s03-released-divider-slot-prefix-p pins prior common age numerator denominator)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age numerator denominator cold)))
      (equal (s03-iterative-engine-saved :divider next)
             (s14-div-slot-state (+ age (len pins)) numerator denominator cold))))
  :hints (("Goal" :induct (s03-released-divider-slot-prefix-p pins prior common age numerator denominator)
           :in-theory (union-theories '(s03-released-divider-slot-prefix-p s03-service-state-after-pins
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::associativity-of-+
                                        acl2::commutativity-of-+ acl2::fold-consts-in-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-one-measured-divider-clock-takes-one-canonical-slot-step (pin (car pins)))
                 (:instance s03-one-divider-clock-can-be-counted-in-either-age-or-prefix-length (pins (cdr pins))))))
  :rule-classes nil)
