(in-package "SV")
(include-book "source-pre-head-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-before-fast-retirement-the-reference-controller-changes-only-the-age
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (operation (car (s14-progress-decode pc pos))))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 3 age) (< age 7)
                  (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (not (member-equal operation '(2 9 11))))
      (equal (cadr (s14-progress-row cursor 91))
             (list 1 0 pc (1+ age) i j k ell pos limit))))
  :rule-classes nil))

(defthmd s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (end (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (< age 7) (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 s03-before-fast-retirement-the-reference-controller-changes-only-the-age
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (pins pin))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-advances-the-saved-cursor-without-engine-fault-premises
                            (pins pin)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p nth len true-listp
                                        car-cons cdr-cons (:e expt) (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defun s03-follow-a-fast-pre-head-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-a-fast-pre-head-prefix (cdr pins) next common (1+ age))))))

(local (defthm s03-fast-prefix-age-advances-without-crossing-the-retirement-clock
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (end (list 1 0 pc end-age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
                  (natp age) (<= end-age 7) (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (implies (< 2 age) (s03-no-simple-issue-through-work-pins-p pins prior common)))))
  :hints (("Goal" :induct (s03-follow-a-fast-pre-head-prefix pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-no-simple-issue-through-work-pins-p
                                        (:induction s03-follow-a-fast-pre-head-prefix)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-no-simple-issue-through-work-pins-p pins prior common))
           :use (s03-fast-prefix-age-advances-without-crossing-the-retirement-clock
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin (car pins))))))
  :rule-classes nil)
