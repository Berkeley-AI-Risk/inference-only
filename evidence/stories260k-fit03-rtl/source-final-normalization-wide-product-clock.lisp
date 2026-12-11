(in-package "SV")
(include-book "source-final-normalization-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wide-product-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-four-final-normalization-wide-product-sites-select-multiply-or-accumulate
  (implies (member-equal pc '(91 92 94 95))
    (let ((op (s03-final-normalization-opcode pc)))
      (and (member-equal pc '(90 91 92 94 95 97))
           (member-equal op '(5 6 7))
           (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98))))
  :hints (("Goal" :in-theory (enable member-equal (:e s03-final-normalization-opcode))))))

(local (defthmd s03-a-measured-live-normalization-pc-age-tuple-reads-the-exact-age-and-live-contacts
  (implies (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) pre)
                  (list pc age 1))
    (and (equal (s03-head-contact "pc" pre) pc)
         (equal (s03-head-contact "age" pre) age)
         (equal (s03-head-contact "live" pre) 1)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(defthm stories260k-fit03-a-released-final-normalization-wide-product-clock-establishes-the-live-slot-controls
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor pc age lane pos)))
    (implies (and (member-equal pc '(91 92 94 95)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s03-wide-product-slot-controls-p pre age (s03-final-normalization-opcode pc))
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use (s03-the-four-final-normalization-wide-product-sites-select-multiply-or-accumulate
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos pos)))
                 stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                 stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                 (:instance s03-a-measured-live-normalization-pc-age-tuple-reads-the-exact-age-and-live-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p nth len true-listp car-cons cdr-cons
                                        (:e bitp) (:e booleanp) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-proper-final-wide-product-prefix-step-preserves-its-site-and-advances-its-age
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (expected (list 1 0 pc (1+ age) lane 0 0 0 pos pos))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common))))
    (implies (and (member-equal pc '(91 92 94 95)) (< age 7) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s03-wide-product-slot-controls-p pre age (s03-final-normalization-opcode pc))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-final-normalization-wide-product-clock-establishes-the-live-slot-controls
                            (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-an-active-final-wide-product-prefix-steps-before-seven
  (implies (and (consp pins) (natp age) (<= 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (< 2 (1+ age))
         (<= 2 (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(local (defun s03-follow-final-wide-product-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-final-wide-product-prefix (cdr pins) next common (1+ age))))))

(defthm stories260k-fit03-a-released-final-wide-product-prefix-follows-its-measured-clock-controls-through-age-seven
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (after (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (end-cursor (list 1 0 pc end-age lane 0 0 0 pos pos))
       (op (s03-final-normalization-opcode pc))
       (first (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))))
    (implies (and (member-equal pc '(91 92 94 95)) (natp age) (<= 2 age) (<= end-age 7)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (implies (and (consp pins) (equal age 2))
                           (s03-wide-product-argument-words-p first op a b c)))
      (and (equal (s03-pre-head-saved-cursor after) end-cursor)
           (s14-progress-domain end-cursor)
           (s03-wide-product-prefix-controls-p pins prior common age op a b c))))
  :hints (("Goal" :induct (s03-follow-final-wide-product-prefix pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-wide-product-prefix-controls-p
                                        (:induction s03-follow-final-wide-product-prefix)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-wide-product-prefix-controls-p pins prior common age
                       (s03-final-normalization-opcode pc) a b c))
           :use (s03-an-active-final-wide-product-prefix-steps-before-seven
                 (:instance s03-a-proper-final-wide-product-prefix-step-preserves-its-site-and-advances-its-age
                            (pin (car pins))))))
  :rule-classes nil)
