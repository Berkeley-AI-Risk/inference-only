(in-package "SV")
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wide-product-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-pre-head-memory-controls-identify-the-physical-age-and-live-bits
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age i j 1 retire))
    (and (equal (s03-head-contact "age" pre) age) (equal (s03-head-contact "live" pre) 1)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-product-selection-excludes-fast-clock-lookup-and-iterative-operations
  (implies (member-equal op '(5 6 7))
    (not (member-equal op '(2 9 11))))
  :hints (("Goal" :in-theory (enable member-equal)))))

(defthm stories260k-fit03-a-released-pre-head-wide-product-clock-has-the-measured-issue-store-and-pipeline-controls
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decode (s14-progress-decode pc pos))
       (op (car decode))
       (end (cadr (s14-progress-row cursor 91))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (member-equal op '(5 6 7)) (equal (nth 6 decode) 0)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s03-wide-product-slot-controls-p pre age op)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-product-selection-excludes-fast-clock-lookup-and-iterative-operations
                            (op (car (s14-progress-decode pc pos))))
                 stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                 stories260k-fit03-a-released-pre-head-fast-edge-advances-the-saved-cursor-without-engine-fault-premises
                 (:instance s03-the-pre-head-memory-controls-identify-the-physical-age-and-live-bits
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (retire (if (equal age 7) 1 0))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-released-wide-product-prefix-clock-before-age-seven-advances-its-age-and-keeps-its-slot
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (end (list 1 0 pc (1+ age) i j k ell pos limit))
       (decode (s14-progress-decode pc pos))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       ((mv next & &) (s03-configured-source-edge prior pin common)))
    (implies (and (< age 7) (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (member-equal (car decode) '(5 6 7)) (equal (nth 6 decode) 0)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s03-wide-product-slot-controls-p pre age (car decode))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-product-selection-excludes-fast-clock-lookup-and-iterative-operations
                            (op (car (s14-progress-decode pc pos))))
                 (:instance stories260k-fit03-a-released-pre-head-wide-product-clock-has-the-measured-issue-store-and-pipeline-controls
                            (pins pin))
                 s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun s03-follow-released-pre-head-product-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-released-pre-head-product-prefix (cdr pins) next common (1+ age))))))

(local (defthm s03-before-the-end-of-a-wide-product-prefix-the-age-is-at-most-six
  (implies (and (consp pins) (natp age) (<= 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (not (equal (1+ age) 2))
         (<= 2 (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-pre-head-wide-product-follows-its-physical-pipeline-through-age-seven
  (b* ((start (list 1 0 pc age i j k ell pos limit))
       (end-age (+ age (len pins)))
       (end (list 1 0 pc end-age i j k ell pos limit))
       (decode (s14-progress-decode pc pos))
       (op (car decode))
       (next (s03-service-state-after-pins pins prior common))
       (first (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))))
    (implies (and (natp age) (<= 2 age) (<= end-age 7) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start) (< pc 98)
                  (member-equal op '(5 6 7)) (equal (nth 6 decode) 0)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (implies (and (consp pins) (equal age 2))
                    (s03-wide-product-argument-words-p first op a b c)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-wide-product-prefix-controls-p pins prior common age op a b c))))
  :hints (("Goal" :induct (s03-follow-released-pre-head-product-prefix pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        s03-wide-product-prefix-controls-p
                                        (:induction s03-follow-released-pre-head-product-prefix)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-wide-product-prefix-controls-p pins prior common age (car (s14-progress-decode pc pos)) a b c))
           :use (s03-before-the-end-of-a-wide-product-prefix-the-age-is-at-most-six
                 (:instance s03-a-released-wide-product-prefix-clock-before-age-seven-advances-its-age-and-keeps-its-slot
                            (pin (car pins))))))
  :rule-classes nil)
