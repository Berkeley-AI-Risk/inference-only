(in-package "SV")
(include-book "source-final-normalization-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-before-retirement-a-fast-normalization-hold-clock-advances-only-the-age-without-issue
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (after (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (expected (list 1 0 pc (1+ age) lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(90 91 92 94 95 97))
                  (< 2 age) (< age 7) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "issue" pre) 0)
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                            (pins pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor member-equal nth
                                        car-cons cdr-cons (:e equal) (:e bitp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-final-normalization-hold-ages (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-final-normalization-hold-ages (cdr pins) next common (1+ age))))))

(local (defthm s03-a-nonempty-released-normalization-hold-prefix-starts-before-retirement-age
  (implies (and (consp pins) (natp age) (< 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (< 2 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-fast-final-normalization-prefix-after-issue-has-no-additional-issue
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (after (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (expected (list 1 0 pc end-age lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (natp age) (< 2 age) (<= end-age 7)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (s03-no-simple-issue-through-work-pins-p pins prior common)
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected))))
  :hints (("Goal" :induct (s03-follow-the-final-normalization-hold-ages pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-no-simple-issue-through-work-pins-p
                                        (:induction s03-follow-the-final-normalization-hold-ages)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-no-simple-issue-through-work-pins-p pins prior common))
           :use (s03-a-nonempty-released-normalization-hold-prefix-starts-before-retirement-age
                 (:instance s03-before-retirement-a-fast-normalization-hold-clock-advances-only-the-age-without-issue
                            (pin (car pins))))))
  :rule-classes nil)
