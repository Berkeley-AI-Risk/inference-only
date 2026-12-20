(in-package "SV")

(include-book "nrm-arith" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-exponent-up-returns-a-fit-or-exhaustion
  (let ((selected (acl2::ssv-exponent-up values exps candidate)))
    (implies (and (integerp candidate) (<= candidate 32))
             (and (integerp selected) (<= candidate selected) (<= selected 32)
                  (implies (< selected 32) (acl2::ssv-fits values exps selected))
                  (implies (and (<= candidate 31) (equal selected 32))
                           (not (acl2::ssv-fits values exps 31))))))
  :hints (("Goal"
           :induct (acl2::ssv-exponent-up values exps candidate)
           :expand ((acl2::ssv-exponent-up values exps candidate) (acl2::ssv-exponent-up values exps 32))
           :in-theory (disable (:definition acl2::ssv-exponent-up) acl2::ssv-fits
                               acl2::nrm-exponent-up-of-fitting acl2::nrm-exponent-up-of-not-fitting
                               acl2::nrm-exponent-up-skips)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-projection-zero-scalar-frame-fits-at-exponent-zero
  (implies (not (acl2::nrm-any-nonzero values)) (acl2::ssv-fits values exps 0))
  :hints (("Goal" :induct (acl2::ssv-fits values exps 0)
           :in-theory (e/d (acl2::ssv-fits acl2::nrm-any-nonzero)
                           (acl2::ssv-rne-shift acl2::ssv-i16-p))))))

(local (defthm fq468-projection-nonzero-scalar-frame-guess-is-an-integer
  (implies (and (acl2::nrm-rows-p values exps) (acl2::ssv-candidate values exps))
           (integerp (acl2::ssv-candidate values exps)))
  :hints (("Goal" :induct (acl2::ssv-candidate values exps)
           :in-theory (e/d (acl2::nrm-rows-p) (integer-length abs signed-byte-p))))
  :rule-classes nil))

(local (defthm fq468-projection-clamped-scalar-guess-is-in-range
  (implies (integerp guess)
           (and (integerp (acl2::nrm-clamp guess))
                (<= -32 (acl2::nrm-clamp guess)) (<= (acl2::nrm-clamp guess) 31)))
  :hints (("Goal" :in-theory (enable acl2::nrm-clamp max min)))
  :rule-classes nil))

(local (defthm fq468-projection-oracle-retains-the-exhausted-search-result
  (let ((guess (acl2::ssv-candidate values exps)))
    (implies (and guess (equal (acl2::ssv-exponent-up values exps (acl2::nrm-clamp guess)) 32)
                  (not (acl2::ssv-fits values exps 31)))
             (equal (acl2::ssv-select-exponent values exps) 32)))
  :hints (("Goal"
           :expand ((acl2::ssv-select-exponent values exps) (acl2::ssv-exponent-down values exps 32))
           :in-theory (e/d (acl2::nrm-clamp)
                           (acl2::ssv-candidate acl2::ssv-select-exponent acl2::ssv-fits
                            acl2::ssv-exponent-up acl2::ssv-exponent-down max min
                            acl2::nrm-exponent-up-of-fitting acl2::nrm-exponent-up-of-not-fitting
                            acl2::nrm-exponent-up-skips))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-oracle-exponent-matches-the-guarded-upward-search
  (let* ((guess (acl2::ssv-candidate values exps))
         (initial (acl2::nrm-clamp guess))
         (selected (acl2::ssv-select-exponent values exps)))
    (implies (acl2::nrm-rows-p values exps)
             (if guess
                 (and (equal selected (acl2::ssv-exponent-up values exps initial))
                      (integerp selected) (<= initial selected) (<= selected 32)
                      (implies (< selected 32) (acl2::ssv-fits values exps selected))
                      (implies (equal selected 32) (not (acl2::ssv-fits values exps 31))))
               (and (equal selected 0) (acl2::ssv-fits values exps 0)))))
  :hints (("Goal"
           :use (fq468-projection-nonzero-scalar-frame-guess-is-an-integer
                 fq468-projection-oracle-retains-the-exhausted-search-result
                 (:instance fq468-projection-clamped-scalar-guess-is-in-range
                   (guess (acl2::ssv-candidate values exps)))
                 (:instance acl2::nrm-candidate-iff-any-nonzero (acl2::values values) (acl2::exps exps))
                 (:instance fq468-projection-exponent-up-returns-a-fit-or-exhaustion
                   (candidate (acl2::nrm-clamp (acl2::ssv-candidate values exps))))
                 (:instance acl2::nrm-select-exponent-when-up-loop-ends
                   (acl2::values values) (acl2::exps exps)
                   (acl2::c (acl2::ssv-exponent-up values exps
                              (acl2::nrm-clamp (acl2::ssv-candidate values exps)))))
                 (:instance acl2::nrm-exponent-up-of-fitting
                   (acl2::values values) (acl2::exps exps)
                   (acl2::c (acl2::ssv-exponent-up values exps
                              (acl2::nrm-clamp (acl2::ssv-candidate values exps))))))
           :in-theory (disable acl2::ssv-select-exponent acl2::nrm-clamp acl2::ssv-candidate acl2::nrm-rows-p
                               acl2::ssv-exponent-up acl2::ssv-exponent-down acl2::ssv-fits acl2::nrm-any-nonzero
                               acl2::nrm-exponent-up-of-fitting acl2::nrm-exponent-up-of-not-fitting
                               acl2::nrm-exponent-up-skips)
           :do-not-induct t))
  :rule-classes nil)
