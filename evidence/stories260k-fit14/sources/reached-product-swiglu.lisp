(in-package "ACL2")
(include-book "swiglu-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5dp-three-swiglu-product-cells
 (let* ((g (tp-read (list :gate i) ram rom tape)) (u (tp-read (list :up i) ram rom tape)) (e (s14-swiglu-exp g ram rom tape))
        (bl (s14-swiglu-block ell pos)) (s3 (s14-reference-span 3 (* 9 i) bl ram rom tape))
        (s4 (s14-reference-span 4 (* 9 i) bl ram rom tape)) (s6 (s14-reference-span 6 (* 9 i) bl ram rom tape)))
  (implies (natp i)
    (and (equal (tp-read (list :up i) s3 rom tape) u)
         (equal (tp-read '(:b) s4 rom tape) (s14-m1-op :mul g u 0))
         (equal (tp-read '(:a) s4 rom tape) (s14-m1-op :sign-select g e 1073741824))
         (equal (tp-read '(:a) s6 rom tape) (s14-m1-op :add 1073741824 e 0)))))
 :hints (("Goal" 
        :expand ((:free (cnt) (s14-swiglu-prefix cnt i ram rom tape)))
        :in-theory (e/d (s14-real-swiglu-span-equals-its-clock-ordered-operations s14-swiglu-cell-step s14-swiglu-exp s14-m1-op tp-value)
                     (tp-read tp-write s14-swiglu-block s14-reference-span s14-reference-span-is-the-m1-block-suffix floor mod round))
          :do-not-induct t))))

(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-swiglu" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-run-plan tp-run-block tp-read tp-write tp-decode
              s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-reference-span-split m5d-computational-prefix-at-site
              m5d-prior-clock-blocks m5d-region-blocks m5d-source-block m5d-pc-index s14-swiglu-block s14-reached-swiglu-row
              s14-reset-layer-entry s14-swiglu-exp s14-m1-op tp-rms tp-layer tp-head tp-attend (tau-system))))
(local (defthmd m5dp-literal-three-swiglu-product-sites
 (implies (member-equal pc '(78 79 81))
  (and (equal (m5d-pc-index pc ell pos i 0 0) (+ (- pc 75) (* 9 i)))
       (equal (m5d-source-block pc ell pos) (s14-swiglu-block ell pos))
       (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos)) (take 38 (tp-layer ell pos)))))
 :hints (("Goal" :cases ((equal pc 78) (equal pc 79) (equal pc 81))
    :in-theory (enable m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block m5d-within-block m5d-body-width
              m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project
              tp-rope tp-attend tp-block s14-swiglu-block nth nthcdr)
      :do-not-induct t))))
(defthmd m5dp-three-swiglu-operands-are-from-the-reached-reference-row
 (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index pc ell pos i 0 0)) (entry (s14-reset-layer-entry pos ell rom tape))
        (row (s14-reached-swiglu-row i ell pos entry rom tape)))
  (implies (and (member-equal pc '(78 79 81)) (natp pos) (natp i))
     (equal (m5d-computational-prefix-at-site pc ix ell pos rom tape)
            (s14-reference-span (- pc 75) (* 9 i) (s14-swiglu-block ell pos) row rom tape))))
 :hints (("Goal" :cases ((equal pc 78) (equal pc 79) (equal pc 81))
  :use (m5dp-literal-three-swiglu-product-sites
      (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
          (index (m5d-pc-index pc ell pos i 0 0)) (rom (stories260k-fixed-rom)))
      (:instance s14-reference-span-split (n (* 9 i)) (m (- pc 75)) (i 0) (block (s14-swiglu-block ell pos))
          (ram (s14-m1-layer-state 38 ell pos (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))
          (rom (stories260k-fixed-rom))))
  :in-theory (e/d (s14-reached-swiglu-row s14-m1-layer-state) (m5d-layout take)) :do-not-induct t)))
(local (defthm m5dp-a16-is-an-integer-that-fits-signed33
 (implies (signed-byte-p 16 x) (and (integerp x) (signed-byte-p 33 x)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))) :rule-classes nil))
(local (defthmd m5dp-three-true-swiglu-cell-widths
 (let* ((rom (stories260k-fixed-rom)) (row (s14-reached-swiglu-row i ell pos entry rom tape)) (bl (s14-swiglu-block ell pos))
        (s3 (s14-reference-span 3 (* 9 i) bl row rom tape)) (s4 (s14-reference-span 4 (* 9 i) bl row rom tape))
        (s6 (s14-reference-span 6 (* 9 i) bl row rom tape)))
  (implies (and (natp i) (< i 172) (natp ell))
    (and (signed-byte-p 33 (tp-read (list :up i) s3 rom tape))
         (signed-byte-p 47 (tp-read '(:b) s4 rom tape)) (signed-byte-p 33 (tp-read '(:a) s4 rom tape))
         (signed-byte-p 47 (tp-read '(:a) s6 rom tape)))))
 :hints (("Goal" :use ((:instance m5dp-a16-is-an-integer-that-fits-signed33 (x (tp-read (list :up i) (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
    (:instance m5dp-a16-is-an-integer-that-fits-signed33 (x (tp-read (list :gate i) (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))) (:instance m5dp-three-swiglu-product-cells (ram (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
   (:instance s14-swiglu-reads-a16-for-every-row-and-leaves-w2-only-a16-inputs (ram entry) (rom (stories260k-fixed-rom)))
   (:instance s14-swiglu-abs-selects-an-admissible-trained-probability
      (g (tp-read (list :gate i) (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))
      (ram (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape)))
   (:instance s14-m1-swiglu-products-and-positive-divisor-fit
     (gate (tp-read (list :gate i) (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))
     (up (tp-read (list :up i) (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))
     (e (s14-swiglu-exp (tp-read (list :gate i) (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)
      (s14-reached-swiglu-row i ell pos entry (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))))
   :in-theory (theory 'minimal-theory) :do-not-induct t))))
(defthmd m5dp-reached-swiglu-product-widths-at-native-pcs-78-79-and-81
 (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index pc ell pos i 0 0)) (ram (m5d-computational-prefix-at-site pc ix ell pos rom tape)))
  (implies (and (member-equal pc '(78 79 81)) (natp i) (< i 172) (natp ell) (natp pos))
    (case pc (78 (signed-byte-p 33 (tp-read (list :up i) ram rom tape)))
             (79 (and (signed-byte-p 47 (tp-read '(:b) ram rom tape)) (signed-byte-p 33 (tp-read '(:a) ram rom tape))))
             (otherwise (signed-byte-p 47 (tp-read '(:a) ram rom tape))))))
 :hints (("Goal" :cases ((equal pc 78) (equal pc 79) (equal pc 81))
    :use (m5dp-three-swiglu-operands-are-from-the-reached-reference-row
         (:instance m5dp-three-true-swiglu-cell-widths (entry (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))))
    :in-theory (disable signed-byte-p) :do-not-induct t)))
