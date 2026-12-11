(in-package "SV")
(include-book "source-layer-normalization-clear-sum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-attention-sum-clear-decodes-copy-and-starts-its-square-scan
  (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (and (equal (car (s14-progress-decode 2 pos)) 0)
         (equal (cadr (s14-progress-row (list 1 0 2 7 0 0 0 ell pos limit) 91))
                (list 1 0 3 0 0 0 0 ell pos limit))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-feed-forward-sum-clear-decodes-copy-and-starts-its-square-scan
  (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (and (equal (car (s14-progress-decode 59 pos)) 0)
         (equal (cadr (s14-progress-row (list 1 0 59 7 0 0 0 ell pos limit) 91))
                (list 1 0 60 0 0 0 0 ell pos limit))))
  :rule-classes nil))

(local (defthmd s03-both-in-layer-sum-clear-instructions-are-copy-and-advance-to-their-square-scan
  (implies (and (member-equal pc '(2 59)) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (and (equal (car (s14-progress-decode pc pos)) 0)
         (equal (cadr (s14-progress-row (list 1 0 pc 7 0 0 0 ell pos limit) 91))
                (list 1 0 (1+ pc) 0 0 0 0 ell pos limit))))
  :hints (("Goal" :use (s03-the-attention-sum-clear-decodes-copy-and-starts-its-square-scan
                         s03-the-feed-forward-sum-clear-decodes-copy-and-starts-its-square-scan)
           :in-theory (union-theories '(member-equal (:e equal) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-copy-cursor-age-is-a-natural-from-zero-through-seven
  (implies (and (equal (car (s14-progress-decode pc pos)) 0)
                (s14-progress-domain (list 1 0 pc age 0 0 0 ell pos limit)))
    (and (natp age) (<= age 7)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc age 0 0 0 ell pos limit)))
           :in-theory (union-theories '(nth member-equal unsigned-byte-p integer-range-p natp
                                        car-cons cdr-cons (:e expt) (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-sum-clear-clock-issues-copy-at-two-and-retires-at-seven
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age 0 0 0 ell pos limit))
       (end (if (equal age 7) (list 1 0 (1+ pc) 0 0 0 0 ell pos limit)
              (list 1 0 pc (1+ age) 0 0 0 ell pos limit))))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "pc" pre) pc) (equal (s03-head-contact "op" pre) 0)
           (equal (s03-head-contact "multiply" pre) 0)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
                 s03-both-in-layer-sum-clear-instructions-are-copy-and-advance-to-their-square-scan
                 s03-a-copy-cursor-age-is-a-natural-from-zero-through-seven
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin pins) (i 0) (j 0) (k 0))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor)
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (i 0) (j 0) (k 0))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-advances-the-saved-cursor-without-engine-fault-premises
                            (i 0) (j 0) (k 0)))
           :in-theory (set-difference-theories
                        (union-theories '(nth len true-listp member-equal car-cons cdr-cons
                                          (:e expt) (:e equal) (:e <) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :cases ((equal age 7))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-five-layer-sum-work-clocks-contain-the-issue-and-four-hold-pins
  (implies (equal (len work) 5)
    (and (consp work) (equal (len (cdr work)) 4)))
  :hints (("Goal" :cases ((consp work)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-a-layer-clear-work-prefix-has-one-physical-copy-issue-and-four-holds
  (b* ((issue-pin (car work))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment prior issue-pin common)))
       (before-retire (s03-service-state-after-pins work prior common))
       (entry (list 1 0 pc 2 0 0 0 ell pos limit))
       (retirement (list 1 0 pc 7 0 0 0 ell pos limit)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common))
      (and (equal (s03-head-contact "pc" issue) pc) (equal (s03-head-contact "op" issue) 0)
           (equal (s03-head-contact "issue" issue) 1) (equal (s03-head-contact "multiply" issue) 0)
           (equal (s03-pre-head-saved-cursor before-retire) retirement) (s14-progress-domain retirement)
           (equal (len (cdr work)) 4)
           (s03-no-simple-issue-through-work-pins-p
             (cdr work) (mv-nth 0 (s03-configured-source-edge prior issue-pin common)) common))))
  :hints (("Goal"
           :use (s03-five-layer-sum-work-clocks-contain-the-issue-and-four-hold-pins
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor (pins work))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car work)))
                 (:instance s03-the-layer-sum-clear-clock-issues-copy-at-two-and-retires-at-seven (age 2) (pins (car work)))
                 (:instance stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
                            (age 3) (i 0) (j 0) (k 0) (pins (cdr work))
                            (prior (mv-nth 0 (s03-configured-source-edge prior (car work) common))))
                 s03-both-in-layer-sum-clear-instructions-are-copy-and-advance-to-their-square-scan
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 2 0 0 0 ell pos limit))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth len true-listp car-cons cdr-cons
                                          (:e bitp) (:e natp) (:e equal) (:e <) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-layer-sum-work-phase-stores-zero-and-enters-the-next-instruction
  (b* ((before-retire (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (entry (list 1 0 pc 2 0 0 0 ell pos limit))
       (end (list 1 0 (1+ pc) 0 0 0 0 ell pos limit)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0))
      (and (equal (nth 1 (s03-saved-scalar-words t next)) 0)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-a-layer-clear-work-prefix-has-one-physical-copy-issue-and-four-holds
                 (:instance s03-the-layer-sum-clear-clock-issues-copy-at-two-and-retires-at-seven
                            (age 7) (pins retire-pin) (prior (s03-service-state-after-pins work prior common)))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor (pins work))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car work)))
                 s03-five-layer-sum-work-clocks-contain-the-issue-and-four-hold-pins
                 (:instance stories260k-fit03-both-layer-normalization-clear-instructions-write-zero-to-the-actual-sum-of-squares
                            (issue-pin (car work)) (hold-pins (cdr work))))
           :in-theory (set-difference-theories
                        (union-theories '((:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-layer-clear-clocks-start-the-square-scan-with-a-zero-physical-sum
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (1+ pc) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (nth 1 (s03-saved-scalar-words t next)) 0)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 (:instance s03-the-layer-sum-clear-clock-issues-copy-at-two-and-retires-at-seven (age 0) (pins (car pins)))
                 (:instance s03-the-layer-sum-clear-clock-issues-copy-at-two-and-retires-at-seven (age 1) (pins (cadr pins))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))))
                 (:instance s03-the-layer-sum-work-phase-stores-zero-and-enters-the-next-instruction
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                     (cadr pins) common))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))))
           :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
