(in-package "SV")
(include-book "source-pre-head-iterative-operation-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-released-root-slot-clock-p (prior pin common age radicand)
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (and (unsigned-byte-p 7 age) (equal (car pin) 1)
         (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 11))
         (implies (equal age 2)
           (equal (4vec-concat 45 (s03-head-contact "arg0" pre) 0) radicand)))))

(defun s03-released-root-slot-prefix-p (pins prior common age radicand)
  (if (endp pins) t
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (and (s03-released-root-slot-clock-p prior (car pins) common age radicand)
           (s03-released-root-slot-prefix-p (cdr pins) next common (1+ age) radicand)))))

(local (defthmd s03-the-root-work-clock-saves-the-configured-source-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
         (mv-nth 0 (s03-configured-source-edge prior pins common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(local (defthmd s03-one-measured-root-clock-takes-one-canonical-slot-step
  (let ((cold (s14-root-cold iter shift remn root value fault))
        (next (mv-nth 0 (s03-configured-source-edge prior pin common))))
    (implies (and (s03-released-root-slot-clock-p prior pin common age radicand)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (equal (s03-iterative-engine-saved :root next)
             (s14-root-slot-state (1+ age) radicand cold))))
  :hints (("Goal"
           :use ((:instance s03-the-root-work-clock-saves-the-configured-source-successor (pins pin))
                 (:instance stories260k-fit03-a-released-root-step-advances-the-mathematical-slot-with-only-the-issue-operand-fixed
                            (pins pin) (rad radicand)))
           :in-theory (union-theories '(s03-released-root-slot-clock-p) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-one-root-clock-can-be-counted-in-either-age-or-prefix-length
  (equal (+ (1+ age) (len pins)) (+ age (1+ (len pins))))
  :rule-classes nil))

(defthm stories260k-fit03-the-actual-root-registers-follow-the-mathematical-slot-through-any-released-prefix
  (let ((cold (s14-root-cold iter shift remn root value fault))
        (next (s03-service-state-after-pins pins prior common)))
    (implies (and (natp age) (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-released-root-slot-prefix-p pins prior common age radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (equal (s03-iterative-engine-saved :root next)
             (s14-root-slot-state (+ age (len pins)) radicand cold))))
  :hints (("Goal" :induct (s03-released-root-slot-prefix-p pins prior common age radicand)
           :in-theory (union-theories '(s03-released-root-slot-prefix-p s03-service-state-after-pins
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::associativity-of-+
                                        acl2::commutativity-of-+ acl2::fold-consts-in-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-one-measured-root-clock-takes-one-canonical-slot-step (pin (car pins)))
                 (:instance s03-one-root-clock-can-be-counted-in-either-age-or-prefix-length (pins (cdr pins))))))
  :rule-classes nil)
