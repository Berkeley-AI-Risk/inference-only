(in-package "SV")
(include-book "source-final-normalization-bank-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-completed-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-fast-prefix-below-retirement-preserves-a-normalized-word-for-one-clock
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (expected (list 1 0 pc (1+ age) lane 0 0 0 pos pos))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (< age 7)
                  (unsigned-byte-p 6 probe) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                            (pins pin))
                 (:instance stories260k-fit03-a-released-final-normalization-edge-preserves-unwritten-normalized-lanes-and-the-available-denominator
                            (pins pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor member-equal nth
                                        car-cons cdr-cons (:e equal) (:e bitp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-fast-normalization-bank-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-fast-normalization-bank-prefix (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-nonempty-fast-normalization-prefix-advances-one-age-toward-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-every-fast-normalization-clock-before-retirement-frames-an-arbitrary-normalized-word
  (b* ((cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (natp age) (<= (+ age (len pins)) 7)
                  (unsigned-byte-p 6 probe) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (equal (s03-physical-final-normalization-word probe next)
             (s03-physical-final-normalization-word probe prior))))
  :hints (("Goal" :induct (s03-follow-the-fast-normalization-bank-prefix pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-the-fast-normalization-bank-prefix))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 s03-a-nonempty-fast-normalization-prefix-advances-one-age-toward-retirement
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-a-fast-prefix-below-retirement-preserves-a-normalized-word-for-one-clock
                            (pin (car pins))))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-fast-normalization-prefix-preserves-the-completed-lanes-through-age-seven
  (b* ((entry (list 1 0 pc age lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (natp age) (<= (+ age (len pins)) 7)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-normalization-prefix-matches-p count prior normalized tape))
      (s03-normalization-prefix-matches-p count next normalized tape)))
  :hints (("Goal"
           :expand ((s03-normalization-prefix-matches-p count (s03-service-state-after-pins pins prior common)
                                                       normalized tape))
           :use ((:instance s03-normalization-prefix-matches-p-necc
                            (probe (s03-normalization-prefix-matches-p-witness
                                     count (s03-service-state-after-pins pins prior common) normalized tape)))
                 (:instance s03-every-fast-normalization-clock-before-retirement-frames-an-arbitrary-normalized-word
                            (probe (s03-normalization-prefix-matches-p-witness
                                     count (s03-service-state-after-pins pins prior common) normalized tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
