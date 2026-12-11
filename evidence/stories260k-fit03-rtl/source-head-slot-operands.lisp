(in-package "SV")
(include-book "source-head-operand-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-scratch-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-tied-logit-fetch-window (prior fetch-pins wait-pins)
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch-pre &) (s03-work-edge (s03-source-edge-environment prior fetch-pins common)))
       ((mv ready wait-pre &) (s03-work-edge (s03-source-edge-environment fetched wait-pins common))))
    (mv ready fetch-pre wait-pre)))

(defthm stories260k-fit03-two-released-head-fetch-clocks-deliver-the-saved-dot-trained-weight-and-normalized-activation
  (b* (((mv ready fetch-pre wait-pre) (s03-tied-logit-fetch-window prior fetch-pins wait-pins))
       (dot (s03-physical-logit-row row prior))
       (activation (s03-physical-final-normalization-word col prior))
       (address (+ (* 64 row) col))
       (regs (s03-physical-head-mac-registers ready)))
    (implies (and (s03-released-tied-logit-clock-p fetch-pre 0 row col)
                  (s03-released-tied-logit-clock-p wait-pre 1 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 16 activation))
      (equal (list (nth 0 regs) (nth 1 regs) (nth 2 regs))
             (list dot (loghead 10 (nth address (s260-trained-rom-words :weights))) activation))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-first-released-tied-logit-clock-fetches-the-three-actual-mac-inputs
                            (pins fetch-pins))
                 (:instance stories260k-fit03-a-released-age-one-head-clock-holds-all-three-fetched-operands-until-issue
                            (prior (mv-nth 0 (s03-work-edge
                                      (s03-source-edge-environment prior fetch-pins (s260-source-configuration)))))
                            (pins wait-pins) (common (s260-source-configuration)))
                 (:instance s03-head-logit-and-normalization-words-use-the-saved-arrays-in-each-configured-edge
                            (pins fetch-pins) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-tied-logit-fetch-window cons-equal
                                        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
