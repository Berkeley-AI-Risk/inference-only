(in-package "SV")

(include-book "residual-lane-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "ihs/basic-definitions" :dir :system :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-silu-index-from-q10 (q10)
  (+ 32768 (max -32768 (min 32767 q10))))

(defund fq468-silu-reference-index (word exponent)
  (fq468-silu-index-from-q10 (acl2::ssv-rne-shift word (- (+ exponent 10)))))

; For normal BFP exponents the RTL uses the narrow branch, the exact
; signed31 left-shift branch, or the sign-only saturation branch.
(defund fq468-silu-narrow-index (word exponent)
  (let ((left (+ exponent 10)))
    (cond ((< left 0) (fq468-silu-index-from-q10 (fq468-residual-align word (- left))))
          ((< left 15) (fq468-silu-index-from-q10 (* word (expt 2 left))))
          ((equal word 0) 32768)
          ((< word 0) 0)
          (t 65535))))

(local
 (defthm fq468-silu-large-left-shift-saturates-by-sign
   (implies (and (integerp word) (integerp left) (<= 15 left))
            (equal (fq468-silu-index-from-q10 (* word (expt 2 left)))
                   (cond ((equal word 0) 32768) ((< word 0) 0) (t 65535))))
   :hints (("Goal"
            :use ((:instance acl2::expt-is-increasing-for-base>1
                             (acl2::r 2) (acl2::i 15) (acl2::j left)))
            :cases ((equal left 15) (equal word 0) (< word 0))
            :in-theory (e/d (fq468-silu-index-from-q10) (expt))
            :nonlinearp t))
   :rule-classes nil))

(defthm fq468-silu-narrow-index-matches-the-reference-for-legal-exponents
  (implies (and (fq468-residual-mantissa-p word) (fq468-residual-exponent-p exponent))
           (equal (fq468-silu-narrow-index word exponent) (fq468-silu-reference-index word exponent)))
  :hints (("Goal"
           :use ((:instance fq468-silu-large-left-shift-saturates-by-sign (left (+ exponent 10))))
           :in-theory (e/d (fq468-silu-narrow-index fq468-silu-reference-index
                            fq468-residual-mantissa-p fq468-residual-exponent-p acl2::ssv-rne-shift)
                           (fq468-silu-index-from-q10 expt acl2::ssv-rne-div))))
  :rule-classes nil)

(defthm fq468-silu-left-shift-fits-the-rtl-branches
  (implies (and (fq468-residual-mantissa-p word) (fq468-residual-exponent-p exponent)
                (<= -10 exponent))
           (let* ((left (+ exponent 10)) (shifted (* word (expt 2 left))))
             (and (signed-byte-p 64 shifted)
                  (implies (< left 15) (signed-byte-p 31 shifted)))))
  :hints (("Goal"
           :use ((:instance acl2::expt-is-increasing-for-base>1
                            (acl2::r 2) (acl2::i (+ exponent 10)) (acl2::j 42))
                 (:instance acl2::expt-is-increasing-for-base>1
                            (acl2::r 2) (acl2::i (+ exponent 10)) (acl2::j 15)))
           :in-theory (e/d (fq468-residual-mantissa-p fq468-residual-exponent-p acl2::ssv-i16-p
                            signed-byte-p acl2::integer-range-p)
                           (expt acl2::exponents-add))
           :nonlinearp t
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-silu-word-address (index)
  (+ 215286 (logtail 4 index)))

(defund fq468-silu-table-value (index image)
  (logext 16 (loghead 16 (logtail (* 16 (loghead 4 index))
                                 (nth (fq468-silu-word-address index) image)))))

(defthm fq468-silu-index-selects-a-lane-in-the-fixed-table-region
  (implies (integerp q10)
           (let* ((index (fq468-silu-index-from-q10 q10))
                  (address (fq468-silu-word-address index)))
             (and (unsigned-byte-p 16 index)
                  (unsigned-byte-p 4 (loghead 4 index))
                  (<= 215286 address) (< address 219382))))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-logtail
                            (acl2::size 4) (acl2::size1 12)
                            (acl2::i (fq468-silu-index-from-q10 q10))))
           :in-theory (e/d (fq468-silu-index-from-q10 fq468-silu-word-address
                            unsigned-byte-p acl2::integer-range-p)
                           (bitops::unsigned-byte-p-of-logtail logtail loghead))))
  :rule-classes nil)

(defund fq468-silu-product (lookup up)
  (* lookup up))

(defund fq468-silu-source-exponent (up-exp)
  (- up-exp 10))

(defthm fq468-silu-product-fits-the-exact-signed-raw-lane
  (implies (and (fq468-residual-mantissa-p lookup) (fq468-residual-mantissa-p up)
                (fq468-residual-exponent-p up-exp))
           (let ((raw (fq468-silu-product lookup up)))
             (and (signed-byte-p 32 raw) (signed-byte-p 50 raw)
                  (<= -1073741823 raw) (<= raw 1073741823)
                  (signed-byte-p 8 (fq468-silu-source-exponent up-exp)))))
  :hints (("Goal" :in-theory (enable fq468-silu-product fq468-silu-source-exponent
                                    fq468-residual-mantissa-p fq468-residual-exponent-p
                                    acl2::ssv-i16-p signed-byte-p acl2::integer-range-p)
           :nonlinearp t))
  :rule-classes nil)
