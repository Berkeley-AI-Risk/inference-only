(in-package "SV")
(include-book "source-final-normalization-scalar-product-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-eight-released-fast-normalization-clocks-preserve-the-physical-activation-bank
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 pc 0 lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(90 91 92 94 95 97))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 6 probe) (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (equal (s03-physical-pre-normalization-x-word probe next)
             (s03-physical-pre-normalization-x-word probe prior))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 7 pins) prior common)) (pins (nthcdr 7 pins)))
                 (:instance stories260k-fit03-a-released-fast-final-normalization-prefix-frames-the-actual-activation-bank-through-age-seven
                            (pins (take 7 pins)) (age 0))
                 (:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))
                            (age 7) (pins (car (nthcdr 7 pins)))))
           :in-theory (union-theories '(member-equal (:e binary-+) (:e <) (:e natp) (:e equal) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-eight-released-bias-or-scale-clocks-retire-the-reference-value-from-the-physical-scalar
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 pc 0 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor pc 7 lane pos))
       (values (s03-normalization-scalars t prior))
       (outputs (s03-normalization-scalars t next))
       (radicand (acl2::s14-m1-op :mac 10737 operand 256)))
    (implies (and (member-equal pc '(92 95))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (if (equal pc 92)
                      (and (acl2::s14-integer-between operand 0 68719476736) (equal (nth 0 values) operand))
                    (and (signed-byte-p 47 operand) (equal (nth 2 values) (loghead 64 operand)))))
      (and (if (equal pc 92)
               (and (equal (nth 1 outputs) radicand) (unsigned-byte-p 45 radicand))
             (equal (nth 2 outputs) (loghead 64 (acl2::s14-m1-op :mul operand 512 0))))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 (:instance stories260k-fit03-the-complete-released-bias-and-scale-slots-store-the-exact-reference-radicand-or-scaled-numerator
                            (fetch-pin (car pins)) (wait-pin (cadr pins))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
