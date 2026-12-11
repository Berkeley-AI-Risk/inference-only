(in-package "SV")
(include-book "source-head-mac-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-live-narrow-projection-product-uses-the-actual-saved-operands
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

(local (defthmd s03-the-narrow-multiplier-output-is-the-measured-product-probe
  (implies (equal (s03-measured-paths '(("core" . "w10_product")) pre) (list product))
    (equal (s03-head-contact "w10_product" pre) product))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact)))))

(defthmd s03-an-active-narrow-product-clock-saves-the-trained-projection-product-and-holds-the-accumulator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (saved (s03-physical-head-mac-registers prior))
       (after (s03-physical-head-mac-registers next))
       (activation (nth 3 saved)) (weight (nth 4 saved)) (acc (nth 5 saved)))
    (implies (and (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) '(0 1 1 6 1 3))
                  (unsigned-byte-p 16 activation) (unsigned-byte-p 10 weight) (unsigned-byte-p 64 acc))
      (equal (list (nth 6 after) (nth 5 after))
             (list (loghead 64 (logext 26 (loghead 26 (* (logext 10 weight) (logext 16 activation))))) acc))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                            (pins pin))
                 (:instance s03-the-live-narrow-projection-product-uses-the-actual-saved-operands
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (saved (s03-physical-head-mac-registers prior)))
                 (:instance stories260k-fit03-measured-w10-lane-returns-the-signed-coefficient-activation-product
                            (env (s03-source-edge-environment prior pin common))
                            (weight (nth 4 (s03-physical-head-mac-registers prior)))
                            (activation (nth 3 (s03-physical-head-mac-registers prior))))
                 (:instance s03-the-narrow-multiplier-output-is-the-measured-product-probe
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (product (loghead 26 (* (logext 10 (nth 4 (s03-physical-head-mac-registers prior)))
                                                    (logext 16 (nth 3 (s03-physical-head-mac-registers prior)))))))
                 (:instance stories260k-fit03-the-mac-product-clock-saves-the-lane-product-and-keeps-the-accumulator
                            (pins pin)
                            (narrow (s03-head-contact "w10_product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (old (nth 6 (s03-physical-head-mac-registers prior)))
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                            (act (nth 3 (s03-physical-head-mac-registers prior)))
                            (coeff (nth 4 (s03-physical-head-mac-registers prior)))
                            (acc (nth 5 (s03-physical-head-mac-registers prior)))))
           :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:type-prescription acl2::loghead-type)
                                        (:linear acl2::loghead-upper-bound) unsigned-byte-p integer-range-p
                                        (:e expt) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
