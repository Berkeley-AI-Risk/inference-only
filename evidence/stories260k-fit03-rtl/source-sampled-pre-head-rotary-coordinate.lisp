(in-package "SV")
(include-book "source-sampled-pre-head-rotary-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "projection-saturation/projection-saturation" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-rotary-word-address (pc lane position)
  (+ (* 4 (+ (if (eq (cadr (s03-rotary-site-operand pc)) :sin) 128 0) (nfix position)))
     (mod (nfix lane) 4)))

(local (defthmd s03-the-rotary-word-address-digits-select-one-of-the-two-planes
  (implies (s03-rotary-site-operand pc)
    (member-eq (cadr (s03-rotary-site-operand pc)) '(:cos :sin)))
  :hints (("Goal" :in-theory (enable s03-rotary-site-operand)))))

(local (defthmd s03-the-physical-rotary-pair-number-is-the-low-two-lane-bits
  (implies (natp lane)
    (and (natp (mod lane 4)) (< (mod lane 4) 4)))
  :hints (("Goal"
           :use ((:instance bitops::mod-to-loghead (bitops::n 2) (bitops::i lane))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size 2) (bitops::size1 2) (bitops::i lane)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (mod loghead))
           :do-not-induct t))))

(defthmd s03-a-reached-rotary-coordinate-selects-the-same-reference-key-through-the-physical-address
  (let ((address (s03-rotary-word-address pc lane position)))
    (implies (and (s03-rotary-site-operand pc) (natp lane) (unsigned-byte-p 7 position))
      (and (unsigned-byte-p 10 address)
           (equal (s260-address-from-pins :rotary address) (s03-rotary-reference-key pc lane position)))))
  :hints (("Goal"
           :cases ((eq (cadr (s03-rotary-site-operand pc)) :sin))
           :use (s03-the-rotary-word-address-digits-select-one-of-the-two-planes
                 s03-the-physical-rotary-pair-number-is-the-low-two-lane-bits
                 (:instance acl2::s14-row-major-digits (acl2::j (mod lane 4)) (acl2::r position) (acl2::cols 4))
                 (:instance acl2::s14-row-major-digits (acl2::j (mod lane 4)) (acl2::r (+ 128 position)) (acl2::cols 4))
                 (:instance acl2::s14-row-major-digits (acl2::j position) (acl2::r 0) (acl2::cols 128))
                 (:instance acl2::s14-row-major-digits (acl2::j position) (acl2::r 1) (acl2::cols 128)))
           :in-theory (e/d (s03-rotary-word-address s03-rotary-reference-key s260-address-from-pins)
                           (floor mod s03-rotary-site-operand))
           :do-not-induct t)))
