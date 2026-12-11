(in-package "SV")
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-activation-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-released-fast-instruction-without-an-x-destination-preserves-each-physical-activation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (op (car (s14-progress-decode pc pos))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal op '(2 9 11))) (not (member-equal pc '(1 58 89)))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-physical-pre-normalization-x-word probe next)
             (s03-physical-pre-normalization-x-word probe prior))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (i lane) (j 0) (k 0))
                 (:instance stories260k-fit03-the-live-pre-head-activation-bank-reads-and-writes-only-the-selected-lanes
                            (column 0) (store (if (equal age 7) 1 0))))
           :in-theory (union-theories '(len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+)
                                        (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defun s03-follow-a-fast-slot-without-an-x-destination (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-a-fast-slot-without-an-x-destination (cdr pins) next common (1+ age))))))

(local (defthm s03-a-prefix-of-one-fast-instruction-has-no-clock-after-age-seven
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 8))
    (and (<= age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 8)
         (implies (consp (cdr pins)) (< age 7))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-fast-slot-without-an-x-destination-frames-the-physical-activation-bank
  (b* ((cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (op (car (s14-progress-decode pc pos)))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal op '(2 9 11))) (not (member-equal pc '(1 58 89)))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (natp age) (<= (+ age (len pins)) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (equal (s03-physical-pre-normalization-x-word probe next)
             (s03-physical-pre-normalization-x-word probe prior))))
  :hints (("Goal" :induct (s03-follow-a-fast-slot-without-an-x-destination pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-a-fast-slot-without-an-x-destination))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((consp (cdr pins)))
           :use (s03-a-prefix-of-one-fast-instruction-has-no-clock-after-age-seven
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor (pins pins))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-a-released-fast-instruction-without-an-x-destination-preserves-each-physical-activation
                            (pins (car pins)))
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin (car pins)) (i lane) (j 0) (k 0)))
           :expand ((s03-service-state-after-pins pins prior common)
                    (:free (saved) (s03-service-state-after-pins (cdr pins) saved common)))
           :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory))))
  :rule-classes nil)
