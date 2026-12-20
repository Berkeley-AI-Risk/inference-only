(in-package "SV")
(include-book "rms-divider-math" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
; The argument uses a generic Euclidean quotient bound, not token enumeration.
(local (defthm qud-euclidean-quotient-bound
 (implies (and (posp denom) (acl2::bd-good-pair magnitude pair denom))
  (and (integerp (car pair)) (<= 0 (car pair)) (<= (car pair) magnitude)))
 :hints (("Goal" :in-theory (enable acl2::bd-good-pair posp natp) :nonlinearp t)) :rule-classes nil))
(local (defthm qud-rounded-pair-bound
 (implies (and (unsigned-byte-p 28 magnitude) (posp denom) (acl2::bd-good-pair magnitude pair denom))
  (signed-byte-p 64 (acl2::bd-rounded pair denom negative)))
 :hints (("Goal" :use qud-euclidean-quotient-bound
  :in-theory (e/d (acl2::bd-rounded signed-byte-p unsigned-byte-p integer-range-p) (acl2::bd-good-pair))
  :do-not-induct t)) :rule-classes nil))
(defthm qud-generic-rounded-division-fits-the-actual-response-word
 (implies (and (integerp numer) (unsigned-byte-p 28 (abs numer)) (posp denom))
  (signed-byte-p 64 (acl2::ssv-rne-div numer denom)))
 :hints (("Goal" :use (
  (:instance acl2::bd-fold-has-exact-quotient-and-remainder (acl2::n (abs numer)) (acl2::d denom))
  (:instance acl2::bd-restoring-digits-and-sign-give-model-rne (acl2::n numer) (acl2::d denom))
  (:instance qud-rounded-pair-bound (magnitude (abs numer)) (pair (acl2::bd-fold (abs numer) denom)) (negative (< numer 0))))
 :in-theory (e/d (abs) (acl2::ssv-rne-div acl2::bd-good-pair acl2::bd-rounded acl2::bd-fold unsigned-byte-p signed-byte-p))
 :do-not-induct t)) :rule-classes nil)
(defthm qud-numerator-domain
 (implies (signed-byte-p 16 x) (unsigned-byte-p 28 (abs (* 4096 x))))
 :hints (("Goal" :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p abs))))
(defthm qud-clip-domain
 (implies (integerp q) (signed-byte-p 16 (acl2::ssv-clip q)))
 :hints (("Goal" :in-theory (enable acl2::ssv-clip signed-byte-p integer-range-p))))
(defthm qud-gain-product-domain
 (implies (and (signed-byte-p 16 unit) (signed-byte-p 10 gamma))
  (signed-byte-p 50 (* unit gamma 18950)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t)))
