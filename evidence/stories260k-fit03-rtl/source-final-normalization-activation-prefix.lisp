(in-package "SV")
(include-book "source-final-normalization-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-fast-normalization-frame-clock-uses-the-configured-saved-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
         (mv-nth 0 (s03-configured-source-edge prior pins common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(local (defthmd s03-a-fast-normalization-clock-before-age-seven-frames-x-and-keeps-the-current-lane
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (expected (list 1 0 pc (1+ age) lane 0 0 0 pos pos))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (next (mv-nth 0 (s03-configured-source-edge prior pins common))))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (< age 7)
                  (unsigned-byte-p 6 probe) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use (s03-the-fast-normalization-frame-clock-uses-the-configured-saved-successor
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                 stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word)
           :in-theory (union-theories '(s03-final-normalization-cursor-successor member-equal nth
                                        car-cons cdr-cons (:e equal) (:e bitp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-fast-normalization-activation-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-fast-normalization-activation-prefix (cdr pins) next common (1+ age))))))

(local (defthm s03-the-fast-normalization-activation-prefix-bound-steps-on-a-nonempty-pin-list
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-fast-final-normalization-prefix-frames-the-actual-activation-bank-through-age-seven
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (after (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (expected (list 1 0 pc end-age lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(90 91 92 94 95 97))
                  (natp age) (<= end-age 7) (unsigned-byte-p 6 probe)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-physical-pre-normalization-x-word probe after)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected))))
  :hints (("Goal" :induct (s03-follow-the-fast-normalization-activation-prefix pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        (:induction s03-follow-the-fast-normalization-activation-prefix)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-fast-normalization-activation-prefix-bound-steps-on-a-nonempty-pin-list
                 (:instance s03-a-fast-normalization-clock-before-age-seven-frames-x-and-keeps-the-current-lane
                            (pins (car pins))))))
  :rule-classes nil)
