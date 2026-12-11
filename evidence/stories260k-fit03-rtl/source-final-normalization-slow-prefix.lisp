(in-package "SV")
(include-book "source-final-normalization-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-slow-normalization-work-clock-saves-the-configured-source-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common)))
         (mv-nth 0 (s03-configured-source-edge prior pin common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(local (defthmd s03-before-retirement-a-quiet-final-root-or-divider-clock-increments-only-the-slot-age
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (next-cursor (list 1 0 pc (1+ age) lane 0 0 0 pos pos))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common))))
    (implies (and (member-equal pc '(93 96)) (< age 127)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (s14-progress-domain cursor)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (and (equal (s03-pre-head-saved-cursor next) next-cursor)
           (s14-progress-domain next-cursor))))
  :hints (("Goal"
           :use (s03-the-slow-normalization-work-clock-saves-the-configured-source-successor
                 (:instance stories260k-fit03-released-final-normalization-advances-the-actual-lane-and-slot-age-with-quiet-fault-checks
                            (pins pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor member-equal
                                        nth car-cons cdr-cons (:e zp) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-slow-normalization-ages (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-slow-normalization-ages (cdr pins) next common (1+ age))))))

(local (defthm s03-the-final-age-count-is-in-range-at-each-proper-prefix
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 127)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-quiet-final-root-or-divider-prefix-counts-the-actual-clocks-to-terminal-age
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (after (s03-service-state-after-pins pins prior common))
       (end (list 1 0 pc (+ age (len pins)) lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(93 96)) (natp age) (<= (+ age (len pins)) 127)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (s14-progress-domain cursor)
                  (s03-released-quiet-pre-head-prefix-p pins prior common))
      (and (equal (s03-pre-head-saved-cursor after) end)
           (s14-progress-domain end))))
  :hints (("Goal" :induct (s03-follow-the-slow-normalization-ages pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-quiet-pre-head-prefix-p
                                        (:induction s03-follow-the-slow-normalization-ages)
                                        s03-the-slow-normalization-work-clock-saves-the-configured-source-successor
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-final-age-count-is-in-range-at-each-proper-prefix
                 (:instance s03-before-retirement-a-quiet-final-root-or-divider-clock-increments-only-the-slot-age
                            (pin (car pins))))))
  :rule-classes nil)
