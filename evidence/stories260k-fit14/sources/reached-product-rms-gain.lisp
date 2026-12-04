(in-package "ACL2")
(include-book "reference-fitted-rms-engine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                         tp-run-plan tp-run-block tp-count tp-read tp-write tp-decode tp-transaction
                         s14-reference-span s14-run-token-prefix s14-reset-layer-entry
                         m5d-computational-prefix-at-site (tau-system))))

(local
 (defthmd m5dp-rms-product-selects-the-original-normalization-block
  (implies (and (member-equal pc '(7 64 95)) (implies (equal pc 95) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc)) (plan (tp-rms gain :x 64 ell pos)))
      (and (equal (m5d-source-block pc ell pos) (cadddr plan))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix pc ell pos) (take 3 plan))))))
  :hints (("Goal" :cases ((equal pc 7) (equal pc 64) (equal pc 95))
    :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
               m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
               tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
               nth nthcdr take)
    :do-not-induct t))))

(local
 (defthmd m5dp-rms-product-prefix-follows-the-first-three-original-rms-blocks
  (implies (and (member-equal pc '(7 64 95)) (natp pos) (implies (equal pc 95) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos)) (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (s14-reference-span index 0 (cadddr plan)
                     (tp-run-plan (take 3 plan) entry rom tape) rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                     (rom (stories260k-fixed-rom)))
           m5dp-rms-product-selects-the-original-normalization-block)
    :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix s14-reached-rms-entry
                    s14-m1-layer-state m5d-run-plan-append)
                  (m5d-layout m5d-region-blocks m5d-source-block tp-layer tp-rms take))
    :do-not-induct t))))

(local (defthmd m5dp-rms-product-index-follows-the-trained-gain-operation
 (implies (member-equal pc '(7 64 95))
   (equal (m5d-pc-index pc ell pos i 0 0) (+ 1 (* 4 i))))
 :hints (("Goal" :cases ((equal pc 7) (equal pc 64))
   :in-theory (enable m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width m5d-pc-dim m5d-layout)
   :do-not-induct t))))
(local (defthmd m5dp-rms-product-first-instruction-of-the-row-stores-its-trained-gain-product
 (implies (and (natp i) (natp ell))
  (let ((bl (cadddr (tp-rms gain :x 64 ell pos))))
     (equal (tp-read '(:a) (s14-reference-span 1 (* 4 i) bl ram rom tape) rom tape)
            (s14-m1-op :mul (tp-read (list :x i) ram rom tape) (s14-rms-gained-word gain ell i ram rom tape) 0))))
 :hints (("Goal" :use ((:instance s14-row-major-digits (cols 4) (r i) (j 0)))
    :expand ((:free (idx bl st) (s14-reference-span 1 idx bl st rom tape)))
    :in-theory (e/d (tp-rms tp-block tp-transaction tp-decode tp-args tp-address tp-index tp-indices
                     tp-loop-env tp-product tp-value s14-m1-op s14-rms-gained-word)
                    (s14-rms-read-gain-is-fixed tp-read tp-write floor mod round s14-reference-span-is-the-m1-block-suffix))
    :do-not-induct t))))
(defthmd m5dp-reached-rms-product-widths-at-native-pcs-7-64-and-95
 (implies (and (member-equal pc '(7 64 95)) (natp i) (< i 64) (natp ell) (natp pos)
               (implies (equal pc 95) (equal ell 0)))
   (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index pc ell pos i 0 0))
          (ram (m5d-computational-prefix-at-site pc ix ell pos rom tape)))
      (signed-byte-p 47 (tp-read '(:a) ram rom tape))))
 :hints (("Goal" :cases ((equal pc 7) (equal pc 64) (equal pc 95))
   :use (m5dp-rms-product-index-follows-the-trained-gain-operation
         (:instance m5dp-rms-product-prefix-follows-the-first-three-original-rms-blocks (index (+ 1 (* 4 i))))
         (:instance s14-reference-span-split (n (* 4 i)) (m 1) (i 0) (block (cadddr (tp-rms (m5d-site-rms-gain pc) :x 64 ell pos)))
            (ram (tp-run-plan (take 3 (tp-rms (m5d-site-rms-gain pc) :x 64 ell pos))
                 (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape) (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
         (:instance m5dp-rms-product-first-instruction-of-the-row-stores-its-trained-gain-product
            (gain (m5d-site-rms-gain pc)) (ram (s14-reached-rms-coordinate (m5d-site-rms-gain pc) i ell pos tape))
            (rom (stories260k-fixed-rom)))
         (:instance s14-trained-rms-gain-provenance-bounds-the-actual-multiply-result-and-division-numerator
             (gain (m5d-site-rms-gain pc))))
    :in-theory (e/d (signed-byte-p s14-reached-rms-coordinate m5d-site-rms-gain)
          (s14-rms-read-gain-is-fixed s14-reached-rms-entry s14-rms-gained-word s14-m1-op m5d-pc-index tp-rms take
           s14-reference-span-is-the-m1-block-suffix))
    :do-not-induct t)))

