(in-package "SV")
(include-book "source-head-mac-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-reference-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-tied-logit-hold-registers-fit-p (saved)
  (b* ((registers (s03-physical-head-mac-registers saved))
       (acc (nth 5 registers)) (product (nth 6 registers)))
    (and (unsigned-byte-p 64 (4vec->upper acc)) (unsigned-byte-p 64 (4vec->lower acc))
         (unsigned-byte-p 64 (4vec->upper product)) (unsigned-byte-p 64 (4vec->lower product)))))

(defthm stories260k-fit03-the-released-tied-mac-window-delivers-the-computed-word-through-retirement
  (b* (((mv added issue-pre product-pre add-pre)
        (s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))
       ((mv held pre5 &) (s03-work-edge (s03-source-edge-environment added hold5-pins common)))
       ((mv retire pre6 &) (s03-work-edge (s03-source-edge-environment held hold6-pins common)))
       (retire-env (s03-source-edge-environment retire retire-pins common))
       (pre7 (mv-nth 1 (s03-work-edge retire-env)))
       (operands (s03-physical-head-mac-registers prior))
       (dot (nth 0 operands)) (weight (nth 1 operands)) (activation (nth 2 operands))
       (value (s03-tied-logit-mac-word dot weight activation)))
    (implies (and (s03-released-tied-logit-clock-p issue-pre 2 row col)
                  (s03-released-tied-logit-clock-p product-pre 3 row col)
                  (s03-released-tied-logit-clock-p add-pre 4 row col)
                  (s03-released-tied-logit-clock-p pre5 5 row col)
                  (s03-released-tied-logit-clock-p pre6 6 row col)
                  (s03-released-tied-logit-clock-p pre7 7 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-hold-registers-fit-p added) (s03-tied-logit-hold-registers-fit-p held))
      (and (equal (s03-head-contact "result" pre7) value)
           (implies (and (equal col 63)
                         (s03-bit-contact-components-fit-p "live" pre7)
                         (s03-bit-contact-components-fit-p "slow" pre7)
                         (s03-bit-contact-components-fit-p "final_age" pre7))
             (equal (s03-measured-paths '("score_write" "score_index" "score") (mv-nth 1 (s03-source-edge retire-env)))
                    (list 1 row (loghead 40 (+ (logext 40 dot) (* (logext 10 weight) (logext 16 activation))))))))))
  :hints (("Goal"
           :use (stories260k-fit03-three-consecutive-released-mac-edges-compute-the-tied-logit-accumulation-word
                 (:instance stories260k-fit03-two-interior-tied-mac-ages-preserve-the-saved-accumulated-result
                            (age 5) (pins hold5-pins)
                            (prior (mv-nth 0 (s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))))
                 (:instance stories260k-fit03-two-interior-tied-mac-ages-preserve-the-saved-accumulated-result
                            (age 6) (pins hold6-pins)
                            (prior (mv-nth 0 (s03-work-edge
                                             (s03-source-edge-environment
                                              (mv-nth 0 (s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))
                                              hold5-pins common)))))
                 (:instance s03-the-released-tied-logit-result-is-the-saved-mac-register (age 7) (pins retire-pins)
                            (prior (mv-nth 0 (s03-work-edge
                                             (s03-source-edge-environment
                                              (mv-nth 0 (s03-work-edge
                                                       (s03-source-edge-environment
                                                        (mv-nth 0 (s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))
                                                        hold5-pins common)))
                                              hold6-pins common)))))
                 (:instance stories260k-fit03-a-released-final-logit-column-sends-the-saved-mac-word-to-the-sampler
                            (pins retire-pins)
                            (prior (mv-nth 0 (s03-work-edge
                                             (s03-source-edge-environment
                                              (mv-nth 0 (s03-work-edge
                                                       (s03-source-edge-environment
                                                        (mv-nth 0 (s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))
                                                        hold5-pins common)))
                                              hold6-pins common)))))
                 (:instance stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
                            (dot (nth 0 (s03-physical-head-mac-registers prior)))
                            (coefficient (nth 1 (s03-physical-head-mac-registers prior)))
                            (activation (nth 2 (s03-physical-head-mac-registers prior)))))
           :in-theory (union-theories '(s03-tied-logit-hold-registers-fit-p s03-tied-logit-mac-word
                                        bitops::unsigned-byte-p-of-loghead (:e equal) (:e nfix) (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
