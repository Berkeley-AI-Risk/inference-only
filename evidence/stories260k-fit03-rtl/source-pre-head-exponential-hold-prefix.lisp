(in-package "SV")
(include-book "source-pre-head-healthy-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-follow-exponential-clocks-after-issue (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-exponential-clocks-after-issue (cdr pins) next common (1+ age))))))

(local (defthmd s03-the-next-exponential-hold-clock-keeps-the-instruction-and-advances-its-age
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (member-equal pc '(48 76)) (< 2 age) (< age 7)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "issue" pre) 0)
           (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after))))
  :hints (("Goal"
           :use (s03-a-released-healthy-exponential-clock-keeps-the-instruction-until-store
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthm s03-a-nonempty-exponential-hold-prefix-can-take-its-first-clock
  (implies (and (consp pins) (natp age) (< 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (< 2 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthmd s03-an-exponential-hold-prefix-preserves-the-instruction-and-has-no-new-issue
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (after-age (+ age (len pins)))
       (after (list 1 0 pc after-age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (member-equal pc '(48 76)) (natp age) (< 2 age) (<= after-age 7)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-pre-head-saved-cursor next) after)
           (s14-progress-domain after)
           (s03-no-simple-issue-through-work-pins-p pins prior common))))
  :hints (("Goal"
           :induct (s03-follow-exponential-clocks-after-issue pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-no-simple-issue-through-work-pins-p
                                        (:induction s03-follow-exponential-clocks-after-issue)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-no-simple-issue-through-work-pins-p pins prior common))
           :use (s03-a-nonempty-exponential-hold-prefix-can-take-its-first-clock
                 (:instance s03-the-next-exponential-hold-clock-keeps-the-instruction-and-advances-its-age
                            (pin (car pins)))))))
