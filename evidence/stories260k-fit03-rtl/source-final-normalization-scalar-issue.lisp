(in-package "SV")
(include-book "source-final-normalization-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-first-two-final-normalization-clocks-deliver-each-selected-scalar-to-the-measured-issue-operand
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (values (s03-normalization-scalars t prior)))
    (implies (and (member-equal pc '(91 92 93 95 96 97))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) (list pc 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) (list pc 1 1)))
      (and (implies (and (member-equal pc '(91 92)) (unsigned-byte-p 48 (nth 0 values)))
                    (equal (s03-head-contact "ss_operand" issue) (nth 0 values)))
           (implies (and (member-equal pc '(93 96)) (unsigned-byte-p 48 (nth 1 values)))
                    (equal (s03-head-contact "den_operand" issue) (nth 1 values)))
           (implies (and (member-equal pc '(95 96 97)) (unsigned-byte-p 64 (nth 2 values)))
                    (equal (s03-head-contact "a_operand" issue) (nth 2 values))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-final-normalization-clocks-capture-the-selected-defined-scalar-at-entry-and-hold-it-through-issue
                            (age 0) (pins fetch-pin))
                 (:instance stories260k-fit03-final-normalization-clocks-capture-the-selected-defined-scalar-at-entry-and-hold-it-through-issue
                            (age 1) (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-the-final-normalization-measured-operands-are-the-actual-saved-latches
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                     wait-pin common))))))
           :in-theory (union-theories '(member-equal nth car-cons cdr-cons cons-equal
                                        (:e equal) (:e unsigned-byte-p) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
