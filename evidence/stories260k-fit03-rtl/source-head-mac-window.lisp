(in-package "SV")
(include-book "source-head-mac-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-tied-logit-mac-word (dot coefficient activation)
  (loghead 64 (+ (loghead 64 (logext 40 dot))
                 (loghead 64 (logext 26 (loghead 26 (* (logext 10 coefficient) (logext 16 activation))))))))

(defun s03-tied-logit-issue-clock-window (issue-pins product-pins add-pins prior common)
  (b* (((mv issued issue-pre &) (s03-work-edge (s03-source-edge-environment prior issue-pins common)))
       ((mv product product-pre &) (s03-work-edge (s03-source-edge-environment issued product-pins common)))
       ((mv final add-pre &) (s03-work-edge (s03-source-edge-environment product add-pins common))))
    (mv final issue-pre product-pre add-pre)))

(defthm stories260k-fit03-three-consecutive-released-mac-edges-compute-the-tied-logit-accumulation-word
  (b* (((mv final issue-pre product-pre add-pre)
        (s03-tied-logit-issue-clock-window issue-pins product-pins add-pins prior common))
       (operands (s03-physical-head-mac-registers prior))
       (dot (nth 0 operands)) (coeff (nth 1 operands)) (activation (nth 2 operands)))
    (implies (and (s03-released-tied-logit-clock-p issue-pre 2 row col)
                  (s03-released-tied-logit-clock-p product-pre 3 row col)
                  (s03-released-tied-logit-clock-p add-pre 4 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coeff) (unsigned-byte-p 16 activation))
      (equal (nth 7 (s03-physical-head-mac-registers final))
             (s03-tied-logit-mac-word dot coeff activation))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-tied-logit-issue-edge-captures-its-saved-dot-and-trained-input-words
                            (pins issue-pins))
                 (:instance stories260k-fit03-a-released-tied-logit-product-edge-multiplies-the-two-saved-operands
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pins common))))
                            (pins product-pins))
                 (:instance stories260k-fit03-a-released-tied-logit-accumulation-edge-adds-the-saved-accumulator-and-product
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pins common)))
                                      product-pins common))))
                            (pins add-pins)))
           :in-theory (union-theories '(s03-tied-logit-issue-clock-window s03-tied-logit-mac-word
                                        car-cons cdr-cons cons-equal bitops::unsigned-byte-p-of-loghead
                                        (:e integerp) (:e nfix) (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
