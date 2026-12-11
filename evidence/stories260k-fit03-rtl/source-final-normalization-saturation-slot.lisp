(in-package "SV")
(include-book "source-final-normalization-saturation-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-bank-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-no-issue-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-alu-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-released-final-saturation-clock-follows-the-measured-saturation-schedule
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 97 age lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 97 age lane pos)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "op" pre) 10)
           (unsigned-byte-p 6 lane)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list 97 age lane 0 1 (if (equal age 7) 1 0)))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 97 age lane 0 0 0 pos pos)))
                 (:instance s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
                            (saved prior))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pc 97) (pins pin))
                 (:instance stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                            (pins pin))
                 (:instance stories260k-fit03-the-released-final-normalization-memory-ports-follow-the-saved-cursor
                            (pc 97) (pins pin)))
           :in-theory (union-theories '(len true-listp (:e s03-final-normalization-opcode) nth car-cons cdr-cons
                                        (:e equal) (:e <) (:e zp) (:e bitp) (:e member-equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-five-pin-saturation-work-phase-has-one-issue-and-four-hold-pins
  (implies (equal (len pins) 5)
    (and (consp pins) (equal (len (cdr pins)) 4)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-the-five-released-saturation-work-clocks-retire-one-fresh-lane-on-the-next-edge
  (b* ((before-retire (s03-service-state-after-pins work prior common))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common))))
       (word (acl2::s03-reference-final-normalization-divided-word lane (acl2::stories260k-fixed-rom) tape))
       (normalized (s03-completed-final-normalization tape))
       (entry (list 1 0 97 2 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 97 7 lane pos)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (consp tape) (signed-byte-p 64 word) (s03-normalization-prefix-matches-p lane prior normalized tape)
                  (equal (s03-head-contact "op" issue) 10) (equal (s03-head-contact "issue" issue) 1)
                  (equal (s03-head-contact "multiply" issue) 0)
                  (equal (s03-head-contact "arg0" issue) (loghead 64 word)))
      (and (s03-normalization-prefix-matches-p (1+ lane) next normalized tape)
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-a-five-pin-saturation-work-phase-has-one-issue-and-four-hold-pins (pins work))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins work))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car work)))
                 (:instance s03-a-released-final-saturation-clock-follows-the-measured-saturation-schedule
                            (age 2) (pin (car work)))
                 (:instance stories260k-fit03-a-released-fast-final-normalization-prefix-after-issue-has-no-additional-issue
                            (pc 97) (age 3) (pins (cdr work))
                            (prior (mv-nth 0 (s03-configured-source-edge prior (car work) common))))
                 (:instance s03-a-released-final-saturation-clock-follows-the-measured-saturation-schedule
                            (age 7) (pin retire-pin) (prior (s03-service-state-after-pins work prior common)))
                 (:instance stories260k-fit03-a-released-fast-normalization-prefix-preserves-the-completed-lanes-through-age-seven
                            (pc 97) (age 2) (count lane) (pins work) (normalized (s03-completed-final-normalization tape)))
                 (:instance stories260k-fit03-a-final-saturation-slot-with-the-reference-divided-operand-writes-the-fresh-normalized-lane
                            (column 0) (issue-pin (car work)) (hold-pins (cdr work))))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor
                                        (:e unsigned-byte-p) (:e natp) (:e equal) (:e <) (:e member-equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-two-released-fetch-pins-follow-their-measured-successor-states
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (pins (list fetch-pin wait-pin)))
    (implies (and (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0))
      (and (s03-released-uncancelled-core-pin-prefix-p pins prior common)
           (equal (s03-service-state-after-pins pins prior common) after-wait))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))))
           :in-theory (union-theories '(endp s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-encoded-saturation-argument-fits-the-physical-word
  (unsigned-byte-p 64 (loghead 64 value))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defthm stories260k-fit03-eight-released-saturation-clocks-write-one-fresh-normalized-lane-and-advance-the-source
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 97 0 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 97 7 lane pos))
       (word (acl2::s03-reference-final-normalization-divided-word lane (acl2::stories260k-fixed-rom) tape))
       (normalized (s03-completed-final-normalization tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (consp tape) (signed-byte-p 64 word)
                  (equal (nth 2 (s03-normalization-scalars t prior)) (loghead 64 word))
                  (s03-normalization-prefix-matches-p lane prior normalized tape))
      (and (s03-normalization-prefix-matches-p (1+ lane) next normalized tape)
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 (:instance s03-an-encoded-saturation-argument-fits-the-physical-word
                            (value (acl2::s03-reference-final-normalization-divided-word lane (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-two-released-fetch-pins-follow-their-measured-successor-states
                            (fetch-pin (car pins)) (wait-pin (cadr pins)))
                 (:instance stories260k-fit03-a-released-fast-normalization-prefix-preserves-the-completed-lanes-through-age-seven
                            (age 0) (pc 97) (count lane) (pins (list (car pins) (cadr pins)))
                            (normalized (s03-completed-final-normalization tape)))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins (take 5 (cddr pins)))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common)))))
                 (:instance s03-a-five-pin-saturation-work-phase-has-one-issue-and-four-hold-pins
                            (pins (take 5 (cddr pins))))
                 (:instance stories260k-fit03-the-two-released-saturation-fetch-clocks-supply-the-physical-saved-quotient-at-issue
                            (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (car (take 5 (cddr pins)))))
                 (:instance s03-the-five-released-saturation-work-clocks-retire-one-fresh-lane-on-the-next-edge
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))))
           :in-theory (set-difference-theories
                        (union-theories '(len car-cons cdr-cons (:e natp) (:e equal) (:e <) (:e member-equal) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
