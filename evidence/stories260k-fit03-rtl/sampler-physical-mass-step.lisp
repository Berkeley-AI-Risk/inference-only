(in-package "SV")
(include-book "sampler-physical-row-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-physical-mass-store"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-mass-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-physical-mass-step (row maximum total packed)
  (let* ((score (car (s03-physical-read-row-clock 1 row packed)))
         (mass (s03-sampler-mass-from-gap-and-lookup maximum score))
         (next-mem (s03-physical-mass-store row mass packed))
         (sum (s03-sampler-mass-sum-next mass row total)))
    (list next-mem (car sum) (cadr sum) (caddr sum))))

(local (defthmd s03-mass-of-a-known-source-score-is-the-reference-value
  (implies (and (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 score)
                (<= (logext 40 score) (logext 40 maximum)))
    (equal (s03-sampler-mass-from-gap-and-lookup maximum score)
           (acl2::ts-mass (logext 40 maximum) (logext 40 score) acl2::*s03-source-sampling-image*)))
  :hints (("Goal"
           :use (stories260k-fit03-source-sampler-gap-and-lookup-produce-the-reference-mass)
           :in-theory (e/d (s03-sampler-mass-from-gap-and-lookup)
                           (svexlist-eval s03-live-sampler-env acl2::ts-mass))))))

(local (defthmd s03-reference-q30-mass-fits-source-mass-register
  (unsigned-byte-p 31 (acl2::ts-mass best score acl2::*s03-source-sampling-image*))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (list score)) (acl2::best best)
                            (acl2::table acl2::*s03-source-sampling-image*)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (acl2::ts-mass))))))

(defthm stories260k-fit03-extracted-mass-step-reads-the-score-and-replaces-it-with-its-reference-mass
  (let* ((word (s03-read-physical-sampler-row row packed))
         (mass (acl2::ts-mass (logext 40 maximum) (logext 40 word) acl2::*s03-source-sampling-image*))
         (next (s03-physical-mass-step row maximum total packed)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe)
                  (s03-sampler-packed-rows-fit-p packed)
                  (unsigned-byte-p 40 word) (unsigned-byte-p 40 maximum)
                  (<= (logext 40 word) (logext 40 maximum)) (unsigned-byte-p 39 total))
      (and (equal (s03-read-physical-sampler-row probe (car next))
                  (if (equal probe row) mass (s03-read-physical-sampler-row probe packed)))
           (equal (cadr next) (+ total mass))
           (equal (caddr next) (loghead 9 (1+ row)))
           (equal (cadddr next) (if (equal row 511) 5 1)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-source-read-score-and-read-mass-clock-exactly-the-selected-row
                            (phase 1) (index row))
                 (:instance s03-mass-of-a-known-source-score-is-the-reference-value
                            (score (s03-read-physical-sampler-row row packed)))
                 (:instance s03-reference-q30-mass-fits-source-mass-register
                            (best (logext 40 maximum)) (score (logext 40 (s03-read-physical-sampler-row row packed))))
                 (:instance stories260k-fit03-source-mass-store-replaces-the-score-and-holds-all-other-rows
                            (index row) (mass (acl2::ts-mass (logext 40 maximum)
                                           (logext 40 (s03-read-physical-sampler-row row packed))
                                           acl2::*s03-source-sampling-image*)))
                 (:instance stories260k-fit03-sampler-mass-sum-clock
                            (mass (acl2::ts-mass (logext 40 maximum)
                                    (logext 40 (s03-read-physical-sampler-row row packed))
                                    acl2::*s03-source-sampling-image*))))
           :in-theory (e/d (s03-physical-mass-step s03-sampler-mass-sum-next)
                           (svexlist-eval s03-live-sampler-env s03-physical-read-row-clock
                            s03-read-physical-sampler-row s03-physical-mass-store acl2::ts-mass))))
  :rule-classes nil)
