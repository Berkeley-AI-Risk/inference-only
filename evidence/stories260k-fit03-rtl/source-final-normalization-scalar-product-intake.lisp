(in-package "SV")
(include-book "source-final-normalization-intake-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-wide-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm stories260k-fit03-the-released-bias-and-scale-intake-clocks-supply-the-saved-scalar-and-reference-literals
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (env (s03-source-edge-environment after-wait issue-pin common))
       (issue (mv-nth 1 (s03-work-edge env)))
       (entry (list 1 0 pc 0 lane 0 0 0 pos pos))
       (issue-cursor (list 1 0 pc 2 lane 0 0 0 pos pos))
       (scalar-index (if (equal pc 92) 0 2))
       (width (if (equal pc 92) 48 64))
       ((list op a b c) (s03-normalization-product-reference-inputs pc 0 0 operand operand)))
    (implies (and (member-equal pc '(92 95))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (signed-byte-p 47 operand)
                  (equal (nth scalar-index (s03-normalization-scalars t prior)) (loghead width operand)))
      (and (equal (s03-pre-head-saved-cursor after-wait) issue-cursor)
           (s14-progress-domain issue-cursor)
           (s03-wide-reference-operands-fit-p op a b c)
           (s03-wide-product-argument-words-p issue op (loghead 64 a) (loghead 64 b) (loghead 64 c)))))
  :hints (("Goal"
           :use (stories260k-fit03-two-released-final-normalization-intake-clocks-reach-issue-with-the-measured-fetch-coordinates
                 stories260k-fit03-the-first-two-final-normalization-clocks-deliver-each-selected-scalar-to-the-measured-issue-operand
                 (:instance stories260k-fit03-a-released-final-normalization-wide-product-clock-establishes-the-live-slot-controls
                            (age 2) (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge
                                     (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       wait-pin common)))))
                 (:instance stories260k-fit03-the-final-square-bias-and-gain-issue-buses-supply-fitted-reference-product-operands
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge
                                     (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       wait-pin common)))
                                   issue-pin common))
                            (sum operand) (acc operand) (x 0) (gain 0)))
           :cases ((equal pc 92))
           :in-theory (union-theories '(s03-normalization-product-reference-inputs s03-normalization-product-fetched-operands-p
                                        member-equal bitops::unsigned-byte-p-of-loghead (:type-prescription acl2::loghead-type)
                                        (:e nfix) (:e signed-byte-p) (:e unsigned-byte-p) (:e <) (:e equal)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
