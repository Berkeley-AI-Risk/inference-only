(in-package "SV")
(include-book "source-head-mac-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-operand-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-tied-logit-pipeline-matches-p (saved age dot coefficient activation)
  (b* ((words (s03-physical-head-mac-registers saved))
       (acc (loghead 64 (logext 40 dot)))
       (product (loghead 64 (logext 26 (loghead 26 (* (logext 10 coefficient) (logext 16 activation)))))))
    (case age
      (0 t)
      ((1 2) (equal (list (nth 0 words) (nth 1 words) (nth 2 words)) (list dot coefficient activation)))
      (3 (equal (list (nth 3 words) (nth 4 words) (nth 5 words)) (list activation coefficient acc)))
      (4 (equal (list (nth 5 words) (nth 6 words)) (list acc product)))
      ((5 6 7) (equal (nth 7 words) (s03-tied-logit-mac-word dot coefficient activation)))
      (otherwise nil))))

(local (defthmd s03-the-pipeline-word-crops-always-produce-defined-sixty-four-bit-words
  (and (unsigned-byte-p 64 (loghead 64 x))
       (unsigned-byte-p 64 (s03-tied-logit-mac-word dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size 64) (bitops::size1 64) (bitops::i x)))
           :in-theory (union-theories '(s03-tied-logit-mac-word bitops::unsigned-byte-p-of-loghead
                                        (:e equal) (:e nfix) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-mac-pipeline-advances-from-age-1
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre 1 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior 1 dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next 2 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-age-one-head-clock-holds-all-three-fetched-operands-until-issue))
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-physical-mac-pipeline-advances-from-age-2
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre 2 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior 2 dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next 3 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-tied-logit-issue-edge-captures-its-saved-dot-and-trained-input-words))
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-physical-mac-pipeline-advances-from-age-3
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre 3 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior 3 dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next 4 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-tied-logit-product-edge-multiplies-the-two-saved-operands)
                 (:instance s03-the-pipeline-word-crops-always-produce-defined-sixty-four-bit-words
                            (x (logext 40 dot))))
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-physical-mac-pipeline-advances-from-age-4
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre 4 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior 4 dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next 5 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-tied-logit-accumulation-edge-adds-the-saved-accumulator-and-product)
                 (:instance s03-the-pipeline-word-crops-always-produce-defined-sixty-four-bit-words
                            (x (logext 40 dot)))
                 (:instance s03-the-pipeline-word-crops-always-produce-defined-sixty-four-bit-words
                            (x (logext 26 (loghead 26 (* (logext 10 coefficient) (logext 16 activation)))))))
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p s03-tied-logit-mac-word
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-physical-mac-pipeline-advances-from-age-5
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre 5 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior 5 dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next 6 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-two-interior-tied-mac-ages-preserve-the-saved-accumulated-result (age 5))
                 (:instance s03-the-pipeline-word-crops-always-produce-defined-sixty-four-bit-words (x 0))
                 stories260k-fit03-the-compiled-mac-accumulator-and-product-always-fit-their-four-state-register-widths)
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-physical-mac-pipeline-advances-from-age-6
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre 6 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior 6 dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next 7 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-two-interior-tied-mac-ages-preserve-the-saved-accumulated-result (age 6))
                 (:instance s03-the-pipeline-word-crops-always-produce-defined-sixty-four-bit-words (x 0))
                 stories260k-fit03-the-compiled-mac-accumulator-and-product-always-fit-their-four-state-register-widths)
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-tied-mac-propagates-its-exact-pipeline-words-each-interior-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-tied-logit-clock-p pre age row col)
                  (not (equal age 0)) (not (equal age 7))
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (s03-tied-logit-pipeline-matches-p prior age dot coefficient activation))
      (s03-tied-logit-pipeline-matches-p next (1+ age) dot coefficient activation)))
  :hints (("Goal"
           :cases ((equal age 1) (equal age 2) (equal age 3) (equal age 4) (equal age 5) (equal age 6))
           :use (s03-the-physical-mac-pipeline-advances-from-age-1
                 s03-the-physical-mac-pipeline-advances-from-age-2
                 s03-the-physical-mac-pipeline-advances-from-age-3
                 s03-the-physical-mac-pipeline-advances-from-age-4
                 s03-the-physical-mac-pipeline-advances-from-age-5
                 s03-the-physical-mac-pipeline-advances-from-age-6)
           :in-theory (union-theories '(s03-released-tied-logit-clock-p unsigned-byte-p integer-range-p
                                        (:e expt) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-post-mac-fetch-frame-exposes-the-three-operand-registers
  (implies (equal (s03-measured-paths *s03-head-mac-saved-paths* post) saved)
    (equal (list (nth 0 saved) (nth 1 saved) (nth 2 saved))
           (list (s03-head-contact "logit_q" post) (s03-head-contact "weight_q" post)
                 (s03-head-contact "n_q" post))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact nth car-cons cdr-cons
                                        (:e svar) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-the-released-tied-mac-fetch-installs-the-physical-inputs-and-trained-coefficient
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv next pre &) (s03-trained-work-edge prior pins))
       (dot (s03-physical-logit-row row prior))
       (coefficient (loghead 10 (acl2::tp-read (list :rom :emb 0 row col) nil rom nil)))
       (activation (s03-physical-final-normalization-word col prior)))
    (implies (s03-released-tied-logit-clock-p pre 0 row col)
      (s03-tied-logit-pipeline-matches-p next 1 dot coefficient activation)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-tied-mac-fetch-uses-the-saved-dot-and-activation-and-the-fixed-reference-coefficient
                            (ram nil) (tape nil))
                 (:instance stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                            (common (s260-source-configuration)))
                 (:instance s03-a-post-mac-fetch-frame-exposes-the-three-operand-registers
                            (post (mv-nth 2 (s03-trained-work-edge prior pins)))
                            (saved (s03-physical-head-mac-registers (mv-nth 0 (s03-trained-work-edge prior pins))))))
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p s03-trained-work-edge (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
