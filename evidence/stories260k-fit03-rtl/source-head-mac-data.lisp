(in-package "SV")
(include-book "source-head-mac-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-contact-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-logit-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-released-tied-logit-clock-p (pre age row col)
  (and (s03-released-head-state-p pre 99 age row col)
       (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 col)))

(defconst *s03-tied-logit-pipeline-controls*
  (s260-child-paths '("core") '("issue" "multiply" "use_w10" "op" "live" "age")))

(local (defthmd s03-declared-bit-sizes-of-the-head-control-contacts
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
                                                         (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal"
           :in-theory (enable s03-four-state-words-fit-the-declared-widths-p s03-measured-paths
                              s03-bit-contact-components-fit-p s03-head-contact bitp)))))

(defthmd s03-released-tied-logit-clock-has-the-active-pipeline-controls
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (s03-released-tied-logit-clock-p pre age row col)
      (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre)
             (list (if (equal age 2) 1 0) 1 1 6 1 age))))
  :hints (("Goal"
           :use (stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                 (:instance s03-declared-bit-sizes-of-the-head-control-contacts (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance stories260k-fit03-a-released-tied-logit-slot-selects-the-trained-lane-and-issues-on-its-third-clock
                            (column col)))
           :in-theory (union-theories '(s03-released-tied-logit-clock-p)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-released-mac-addition-reads-the-accumulator-and-product-from-saved-state
  (implies (and (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) '(0 1 1 6 1 4))
                (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved))
    (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
           (list 1 4 1 6 (nth 5 saved) (nth 6 saved) (nth 7 saved))))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth s260-pipeline-inputs)))))

(defthm stories260k-fit03-a-released-tied-logit-accumulation-edge-adds-the-saved-accumulator-and-product
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-physical-head-mac-registers prior))
       (acc (nth 5 saved)) (product (nth 6 saved)))
    (implies (and (s03-released-tied-logit-clock-p pre 4 row col)
                  (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product))
      (equal (nth 7 (s03-physical-head-mac-registers next)) (loghead 64 (+ acc product)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-released-tied-logit-clock-has-the-active-pipeline-controls
                            (env (s03-source-edge-environment prior pins common)) (age 4))
                 (:instance s03-the-released-mac-addition-reads-the-accumulator-and-product-from-saved-state
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-physical-head-mac-registers prior)))
                 (:instance stories260k-fit03-the-mac-accumulation-clock-saves-the-sum-of-its-measured-operands
                            (acc (nth 5 (s03-physical-head-mac-registers prior)))
                            (product (nth 6 (s03-physical-head-mac-registers prior)))
                            (old (nth 7 (s03-physical-head-mac-registers prior)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(local (defthmd s03-the-live-tied-product-reads-the-narrow-lane-and-saved-mac-registers
  (implies (and (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) '(0 1 1 6 1 3))
                (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved))
    (let ((weight (nth 4 saved)) (activation (nth 3 saved))
          (x (s03-head-contact "mul_a" pre)) (y (s03-head-contact "mul_b" pre)))
      (and (equal (s03-measured-paths *s03-w10-product-inputs* pre) (list weight activation))
           (equal (s03-measured-paths (s260-pipeline-inputs :product) pre)
                  (list 1 3 1 1 (s03-head-contact "w10_product" pre) x y (nth 6 saved)))
           (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                  (list 0 1 1 6 (s03-head-contact "arg0" pre) (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
                        activation weight x y (nth 5 saved))))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact nth s260-pipeline-inputs)))))

(local (defthmd s03-narrow-product-contact-singleton-yields-its-word
  (implies (equal (s03-measured-paths '(("core" . "w10_product")) pre) (list product))
    (equal (s03-head-contact "w10_product" pre) product))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact)))))

(defthm stories260k-fit03-a-released-tied-logit-product-edge-multiplies-the-two-saved-operands
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-physical-head-mac-registers prior))
       (after (s03-physical-head-mac-registers next))
       (activation (nth 3 saved)) (weight (nth 4 saved)) (acc (nth 5 saved)))
    (implies (and (s03-released-tied-logit-clock-p pre 3 row col)
                  (unsigned-byte-p 16 activation) (unsigned-byte-p 10 weight)
                  (unsigned-byte-p 64 acc))
      (equal (list (nth 6 after) (nth 5 after))
             (list (loghead 64 (logext 26 (loghead 26 (* (logext 10 weight) (logext 16 activation))))) acc))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-released-tied-logit-clock-has-the-active-pipeline-controls
                            (env (s03-source-edge-environment prior pins common)) (age 3))
                 (:instance s03-the-live-tied-product-reads-the-narrow-lane-and-saved-mac-registers
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-physical-head-mac-registers prior)))
                 (:instance stories260k-fit03-measured-w10-lane-returns-the-signed-coefficient-activation-product
                            (env (s03-source-edge-environment prior pins common))
                            (weight (nth 4 (s03-physical-head-mac-registers prior)))
                            (activation (nth 3 (s03-physical-head-mac-registers prior))))
                 (:instance s03-narrow-product-contact-singleton-yields-its-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (product (loghead 26 (* (logext 10 (nth 4 (s03-physical-head-mac-registers prior)))
                                                    (logext 16 (nth 3 (s03-physical-head-mac-registers prior)))))))
                 (:instance stories260k-fit03-the-mac-product-clock-saves-the-lane-product-and-keeps-the-accumulator
                            (narrow (s03-head-contact "w10_product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (old (nth 6 (s03-physical-head-mac-registers prior)))
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (act (nth 3 (s03-physical-head-mac-registers prior)))
                            (coeff (nth 4 (s03-physical-head-mac-registers prior)))
                            (acc (nth 5 (s03-physical-head-mac-registers prior)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) car-cons cdr-cons cons-equal
                                        bitops::unsigned-byte-p-of-loghead (:type-prescription acl2::loghead-type) (:linear acl2::loghead-upper-bound))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
