(in-package "SV")
(include-book "source-final-normalization-square-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-wide-product-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-square-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-first-two-square-prefix-edges-save-the-measured-successors-and-release-conditions
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait (car work) common)))
       (prefix (list* fetch-pin wait-pin work)))
    (implies (and (consp work) (s03-released-uncancelled-core-pin-prefix-p prefix prior common))
      (and (equal (s03-service-state-after-pins prefix prior common)
                  (s03-service-state-after-pins work after-wait common))
           (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
           (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
           (equal (car (car work)) 1) (equal (s03-head-contact "cancel" issue) 0)
           (s03-released-uncancelled-core-pin-prefix-p work after-wait common))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))))
           :expand ((:free (saved) (s03-released-uncancelled-core-pin-prefix-p work saved common)))
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-complete-released-square-row-accumulates-the-actual-activation-and-preserves-the-activation-bank
  (b* ((prefix (list* fetch-pin wait-pin work))
       (before-retire (s03-service-state-after-pins prefix prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (entry (list 1 0 91 0 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor 91 7 lane pos))
       (updated (acl2::s14-m1-op :mac sum x x)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (equal (len work) 5)
                  (s03-released-uncancelled-core-pin-prefix-p prefix prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (signed-byte-p 16 x) (acl2::s14-integer-between sum 0 (* lane 1073741824))
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (nth 0 (s03-normalization-scalars t next)) updated)
           (acl2::s14-integer-between updated 0 (* (1+ lane) 1073741824))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use (s03-the-first-two-square-prefix-edges-save-the-measured-successors-and-release-conditions
                 (:instance acl2::stories260k-fit03-each-of-the-64-reference-square-steps-fits-the-physical-accumulator-with-no-truncation
                            (acl2::lane lane) (acl2::sum sum) (acl2::x x))
                 (:instance acl2::s03-a-reference-square-row-adds-the-signed-square-to-the-current-sum
                            (acl2::sum sum) (acl2::x x))
                 (:instance stories260k-fit03-the-released-square-intake-presents-the-saved-sum-and-selected-activation-to-the-physical-mac
                            (issue-pin (car work)))
                 (:instance stories260k-fit03-each-complete-final-normalization-wide-product-retires-its-reference-word-to-the-physical-scalar
                            (prior (mv-nth 0 (s03-work-edge
                                     (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       wait-pin common))))
                            (pins work) (pc 91) (x sum) (y x) (z x))
                 (:instance stories260k-fit03-a-released-fast-final-normalization-prefix-frames-the-actual-activation-bank-through-age-seven
                            (pc 91) (age 0) (pins (list* fetch-pin wait-pin work)))
                 (:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
                            (prior (s03-service-state-after-pins (list* fetch-pin wait-pin work) prior common))
                            (pc 91) (age 7) (pins retire-pin)))
           :in-theory (union-theories '(acl2::s14-integer-between signed-byte-p integer-range-p
                                        (:e s03-final-normalization-opcode) (:e nth)
                                        len car-cons cdr-cons (:e equal) (:e member-equal)
                                        (:e <) (:e natp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
