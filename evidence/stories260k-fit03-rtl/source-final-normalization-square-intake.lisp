(in-package "SV")
(include-book "source-final-normalization-intake-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-wide-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm stories260k-fit03-the-released-square-intake-presents-the-saved-sum-and-selected-activation-to-the-physical-mac
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (env (s03-source-edge-environment after-wait issue-pin common))
       (issue (mv-nth 1 (s03-work-edge env)))
       (entry (list 1 0 91 0 lane 0 0 0 pos pos))
       (issue-cursor (list 1 0 91 2 lane 0 0 0 pos pos)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (unsigned-byte-p 6 lane) (signed-byte-p 16 x) (signed-byte-p 48 sum)
                  (equal (nth 0 (s03-normalization-scalars t prior)) (loghead 48 sum))
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (s03-pre-head-saved-cursor after-wait) issue-cursor)
           (s14-progress-domain issue-cursor)
           (s03-wide-reference-operands-fit-p 6 sum x x)
           (s03-wide-product-argument-words-p issue 6 (loghead 64 sum) (loghead 64 x) (loghead 64 x)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-two-released-final-normalization-intake-clocks-reach-issue-with-the-measured-fetch-coordinates
                            (pc 91))
                 (:instance stories260k-fit03-the-final-square-and-gain-fetch-clocks-deliver-the-selected-saved-activation-to-issue
                            (pc 91))
                 (:instance stories260k-fit03-the-first-two-final-normalization-clocks-deliver-each-selected-scalar-to-the-measured-issue-operand
                            (pc 91))
                 (:instance stories260k-fit03-a-released-final-normalization-wide-product-clock-establishes-the-live-slot-controls
                            (pc 91) (age 2) (pins issue-pin)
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
                            (gain 0) (acc 0)))
           :in-theory (union-theories '(s03-normalization-product-reference-inputs s03-normalization-product-fetched-operands-p
                                        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e signed-byte-p)
                                        (:e unsigned-byte-p) (:e member-equal) (:e <) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
