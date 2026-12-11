(in-package "SV")
(include-book "sampler-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/sampler-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm s03-sampling-image-is-q30
  (and (acl2::ts-q30-masses-p acl2::*s03-source-sampling-image*)
       (equal (car acl2::*s03-source-sampling-image*) #x40000000))
  :rule-classes nil)

(defthmd s03-lookup-index-fits-on-the-uncut-path
  (implies (and (natp difference) (< (ash difference -8) 4096))
           (unsigned-byte-p 12 (ash difference -8)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd s03-sampler-nonnegative-signed-difference-is-exact
  (implies (<= (logext 40 score) (logext 40 maximum))
    (equal (loghead 40 (- (logext 40 maximum) (logext 40 score)))
           (- (logext 40 maximum) (logext 40 score))))
  :hints (("Goal"
           :use ((:instance acl2::ts-signed-score-difference-fits-the-fitted-word
                            (acl2::best (logext 40 maximum)) (acl2::score (logext 40 score))))
           :in-theory (disable logext loghead acl2::ts-signed-score-difference-fits-the-fitted-word))))

(defthm stories260k-fit03-source-sampler-gap-and-lookup-produce-the-reference-mass
  (implies (and (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 score)
                (<= (logext 40 score) (logext 40 maximum)))
    (let* ((gap-state (svexlist-eval
                      *s03-gap-equations*
                      (s03-live-sampler-env 2 (list (cons "maximum" maximum) (cons "row_data" score)))))
           (mass-state (svexlist-eval
                       *s03-mass-lookup-equations*
                       (acons "exp_rom" acl2::*s03-packed-sampling-image*
                              (s03-live-sampler-env (cadr gap-state)
                                                    (list (cons "difference" (car gap-state))))))))
      (equal mass-state (list (acl2::ts-mass (logext 40 maximum) (logext 40 score)
                                             acl2::*s03-source-sampling-image*)
                              4))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-mass-gap-clock (word score))
                 (:instance stories260k-fit03-source-sampler-lookup-and-cutoff
                            (difference (loghead 40 (- (logext 40 maximum) (logext 40 score)))))
                 (:instance stories260k-fit03-source-packed-sampler-rom-has-the-authenticated-entry
                            (address (ash (- (logext 40 maximum) (logext 40 score)) -8)))
                 (:instance s03-lookup-index-fits-on-the-uncut-path
                            (difference (- (logext 40 maximum) (logext 40 score)))))
           :in-theory (e/d (acl2::ts-mass s03-sampler-nonnegative-signed-difference-is-exact
                                          bitops::unsigned-byte-p-of-loghead)
                           (svexlist-eval s03-live-sampler-env s03-sampler-packed-mass
                            loghead logext ash nth nfix ifix))))
  :rule-classes nil)
