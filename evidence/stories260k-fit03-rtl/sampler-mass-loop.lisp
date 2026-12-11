(in-package "SV")
(include-book "sampler-mass-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-score-maximum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampler-mass-from-gap-and-lookup (maximum score)
  (let* ((gap-state (svexlist-eval
                    *s03-gap-equations*
                    (s03-live-sampler-env 2 (list (cons "maximum" maximum) (cons "row_data" score)))))
         (mass-state (svexlist-eval
                     *s03-mass-lookup-equations*
                     (acons "exp_rom" acl2::*s03-packed-sampling-image*
                       (s03-live-sampler-env (cadr gap-state) (list (cons "difference" (car gap-state))))))))
    (car mass-state)))

(defund s03-sampler-mass-sum-next (mass row total)
  (svexlist-eval *s03-mass-sum-equations*
                 (s03-live-sampler-env 4 (list (cons "total" total) (cons "mass" mass) (cons "row" row)))))

(defun s03-sampler-ordered-mass-scan (scores maximum row total)
  (if (endp scores) (mv nil total)
    (let* ((mass (s03-sampler-mass-from-gap-and-lookup maximum (car scores)))
           (next (s03-sampler-mass-sum-next mass row total)))
      (if (endp (cdr scores)) (mv (list mass) (car next))
        (mv-let (masses result)
          (s03-sampler-ordered-mass-scan (cdr scores) maximum (cadr next) (car next))
          (mv (cons mass masses) result))))))

(defun s03-bounded-score-words-p (scores maximum)
  (if (endp scores) t
    (and (unsigned-byte-p 40 (car scores))
         (<= (logext 40 (car scores)) (logext 40 maximum))
         (s03-bounded-score-words-p (cdr scores) maximum))))

(local (defthmd s03-reference-mass-is-a-natural-q30-word
  (let ((mass (acl2::ts-mass best score acl2::*s03-source-sampling-image*)))
    (and (natp mass) (<= mass #x40000000)))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (list score)) (acl2::best best)
                            (acl2::table acl2::*s03-source-sampling-image*)))
           :in-theory (disable acl2::ts-mass)))))

(local (defthmd s03-reference-mass-linear-bound
  (<= (acl2::ts-mass best score acl2::*s03-source-sampling-image*) #x40000000)
  :hints (("Goal" :use (s03-reference-mass-is-a-natural-q30-word)
           :in-theory (disable acl2::ts-mass)))
  :rule-classes :linear))

(local (defthmd s03-compiled-sampler-mass-is-the-reference-q30-mass
  (implies (and (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 score)
                (<= (logext 40 score) (logext 40 maximum)))
    (let ((mass (s03-sampler-mass-from-gap-and-lookup maximum score)))
      (and (equal mass (acl2::ts-mass (logext 40 maximum) (logext 40 score) acl2::*s03-source-sampling-image*))
           (natp mass) (<= mass #x40000000))))
  :hints (("Goal"
           :use (stories260k-fit03-source-sampler-gap-and-lookup-produce-the-reference-mass
                 s03-sampling-image-is-q30
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (list (logext 40 score)))
                            (acl2::best (logext 40 maximum)) (acl2::table acl2::*s03-source-sampling-image*)))
           :in-theory (e/d (s03-sampler-mass-from-gap-and-lookup)
                           (svexlist-eval s03-live-sampler-env acl2::ts-mass))))))

(local (defthmd s03-compiled-sampler-adds-each-q30-mass
  (implies (and (natp row) (< row 512) (natp total) (<= total (* row #x40000000))
                (natp mass) (<= mass #x40000000))
    (and (equal (s03-sampler-mass-sum-next mass row total)
                (list (+ total mass) (if (equal row 511) 0 (1+ row)) (if (equal row 511) 5 1)))
         (natp (+ total mass)) (<= (+ total mass) (* (1+ row) #x40000000))))
  :hints (("Goal"
           :use (stories260k-fit03-sampler-mass-sum-clock)
           :in-theory (e/d (s03-sampler-mass-sum-next unsigned-byte-p integer-range-p)
                           (svexlist-eval s03-live-sampler-env loghead))))))

(defthm stories260k-fit03-ordered-source-mass-steps-compute-reference-masses-and-total
  (implies (and (unsigned-byte-p 40 maximum) (s03-bounded-score-words-p scores maximum)
                (natp row) (<= (+ row (len scores)) 512) (natp total) (<= total (* row #x40000000)))
    (let ((masses (acl2::ts-masses (s03-signed-score-words scores) (logext 40 maximum)
                                  acl2::*s03-source-sampling-image*)))
      (equal (s03-sampler-ordered-mass-scan scores maximum row total)
             (mv masses (+ total (acl2::ts-total masses))))))
  :hints (("Goal"
           :induct (s03-sampler-ordered-mass-scan scores maximum row total)
           :in-theory (e/d (s03-compiled-sampler-mass-is-the-reference-q30-mass
                            s03-compiled-sampler-adds-each-q30-mass s03-reference-mass-is-a-natural-q30-word
                            s03-reference-mass-linear-bound)
                           (s03-sampler-mass-from-gap-and-lookup s03-sampler-mass-sum-next acl2::ts-mass))))
  :rule-classes nil)
