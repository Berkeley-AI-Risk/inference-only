(in-package "SV")
(include-book "source-final-normalization-clear-sum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-intake-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-no-issue-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-released-final-clear-clock-drives-the-zero-copy-issue-and-retirement
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 90 age lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 90 age lane pos)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "pc" pre) 90)
           (equal (s03-head-contact "op" pre) 0)
           (equal (s03-head-contact "multiply" pre) 0)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use (stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 90 age lane 0 0 0 pos pos)))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pc 90))
                 stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault)
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons
                                        (:e s03-final-normalization-opcode) (:e equal) (:e <)
                                        (:e zp) (:e bitp) (:e member-equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-five-work-edges-have-one-issue-and-four-hold-pins
  (implies (equal (len pins) 5)
    (and (consp pins) (equal (len (cdr pins)) 4)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-a-released-zero-copy-work-phase-clears-the-physical-sum-and-enters-the-first-square-lane
  (b* ((before-retire (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (entry (list 1 0 90 2 lane 0 0 0 pos pos))
       (end (list 1 0 91 0 0 0 0 0 pos pos)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0))
      (and (equal (nth 0 (s03-normalization-scalars t next)) 0)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-five-work-edges-have-one-issue-and-four-hold-pins (pins work))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins work))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car work)))
                 (:instance s03-the-released-final-clear-clock-drives-the-zero-copy-issue-and-retirement
                            (age 2) (pins (car work)))
                 (:instance stories260k-fit03-a-released-fast-final-normalization-prefix-after-issue-has-no-additional-issue
                            (pc 90) (age 3) (pins (cdr work))
                            (prior (mv-nth 0 (s03-configured-source-edge prior (car work) common))))
                 (:instance s03-the-released-final-clear-clock-drives-the-zero-copy-issue-and-retirement
                            (age 7) (pins retire-pin)
                            (prior (s03-service-state-after-pins (cdr work)
                                      (mv-nth 0 (s03-configured-source-edge prior (car work) common)) common)))
                 (:instance stories260k-fit03-the-issued-final-normalization-clear-slot-zeros-the-actual-sum-of-squares
                            (issue-pin (car work)) (hold-pins (cdr work))))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor s03-normalization-scalars
                                        (:e natp) (:e equal) (:e <) (:e member-equal) (:e binary-+)
                                        nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-clocks-of-the-final-clear-slot-prepare-the-square-scan-with-zero-sum
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (end (list 1 0 91 0 0 0 0 0 pos pos)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (nth 0 (s03-normalization-scalars t next)) 0)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 (:instance stories260k-fit03-two-released-final-normalization-intake-clocks-reach-issue-with-the-measured-fetch-coordinates
                            (pc 90) (fetch-pin (car pins)) (wait-pin (cadr pins)))
                 (:instance s03-a-released-zero-copy-work-phase-clears-the-physical-sum-and-enters-the-first-square-lane
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                     (cadr pins) common))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))))
           :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
