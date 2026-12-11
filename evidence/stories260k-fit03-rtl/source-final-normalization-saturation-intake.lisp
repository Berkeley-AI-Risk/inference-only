(in-package "SV")
(include-book "source-final-normalization-intake-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-a"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-two-released-saturation-fetch-clocks-supply-the-physical-saved-quotient-at-issue
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (entry (list 1 0 97 0 lane 0 0 0 pos pos))
       (issue-cursor (list 1 0 97 2 lane 0 0 0 pos pos))
       (quotient (nth 2 (s03-normalization-scalars t prior))))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (unsigned-byte-p 64 quotient))
      (and (equal (s03-pre-head-saved-cursor after-wait) issue-cursor)
           (s14-progress-domain issue-cursor)
           (equal (s03-head-contact "op" issue) 10)
           (equal (s03-head-contact "issue" issue) 1)
           (equal (s03-head-contact "multiply" issue) 0)
           (equal (s03-head-contact "arg0" issue) quotient))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-two-released-final-normalization-intake-clocks-reach-issue-with-the-measured-fetch-coordinates
                            (pc 97))
                 (:instance stories260k-fit03-the-first-two-final-normalization-clocks-deliver-each-selected-scalar-to-the-measured-issue-operand
                            (pc 97))
                 (:instance s03-the-final-normalization-measured-operands-are-the-actual-saved-latches
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths (cursor (list 1 0 97 2 lane 0 0 0 pos pos)))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pc 97) (age 2) (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 (:instance stories260k-fit03-the-final-saturation-issue-bus-uses-the-physical-saved-a-operand
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common))))))
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp (:e s03-final-normalization-opcode) s03-normalization-scalars
                                          (:e unsigned-byte-p) (:e member-equal) (:e bitp) (:e equal) (:e <)
                                          nth car-cons cdr-cons cons-equal (:e zp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
