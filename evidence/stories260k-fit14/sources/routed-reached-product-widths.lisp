(in-package "SV")
(include-book "routed-product-entry-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reached-product-source-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (in-theory (disable acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) acl2::tp-read
         acl2::m5d-live-coordinate-p acl2::m5d-pc-index acl2::m5d-computational-prefix-at-site)))
(defthmd s14-selected-product-widths-are-the-actual-original-computational-cells
 (implies (and (natp i) (natp j))
   (equal (s14-model-widths-for-selected-product pc
           (s14-m1-multiply-source-words (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)) ram rom tape))
          (acl2::m5dp-product-source-cells-fit-p pc i j ram rom tape)))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92) (equal pc 7) (equal pc 64) (equal pc 95) (equal pc 54) (equal pc 85) (equal pc 78) (equal pc 79) (equal pc 81))
    :in-theory (e/d (s14-model-widths-for-selected-product acl2::m5dp-product-source-cells-fit-p
                      s14-m1-multiply-source-words s14-entry-locals acl2::tp-args acl2::tp-index acl2::tp-address
                      acl2::tp-indices acl2::tp-get pairlis$ nth)
                     (acl2::tp-read signed-byte-p))
    :do-not-induct t)))
(defthmd s14-every-reached-original-computational-prefix-discharges-the-fitted-product-width-domain
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
    (let* ((rom (acl2::stories260k-fixed-rom)) (ix (acl2::m5d-pc-index pc ell pos i j k))
           (ram (acl2::m5d-computational-prefix-at-site pc ix ell pos rom tape))
           (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))))
       (s14-model-widths-for-selected-product pc (s14-m1-multiply-source-words decoded ram rom tape))))
 :hints (("Goal" :use ((:instance acl2::m5dp-the-original-computational-prefix-satisfies-all-eleven-product-source-widths
                           (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                           (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
                       (:instance s14-selected-product-widths-are-the-actual-original-computational-cells
                         (rom (acl2::stories260k-fixed-rom))
                         (ram (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k) ell pos (acl2::stories260k-fixed-rom) tape))))
    :in-theory (union-theories (theory 'minimal-theory) '(acl2::m5d-live-coordinate-p)) :do-not-induct t)))

