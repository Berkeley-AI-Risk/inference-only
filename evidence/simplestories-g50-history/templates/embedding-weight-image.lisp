(include-book "embedding-packed-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defun fq468-embedding-lane-codes-valid-p (n packed)
  (or (zp n)
      (and (not (equal (loghead 10 packed) 512))
           (fq468-embedding-lane-codes-valid-p (1- n) (logtail 10 packed)))))

(defun fq468-embedding-column-codes-valid-p (n packed)
  (or (zp n)
      (and (fq468-embedding-lane-codes-valid-p 64 (loghead 640 packed))
           (fq468-embedding-column-codes-valid-p (1- n) (logtail 640 packed)))))

(defun fq468-embedding-group-codes-valid-p (n words)
  (or (zp n)
      (and (fq468-embedding-column-codes-valid-p 256 (acl2::ssv-region words 0 640))
           (fq468-embedding-group-codes-valid-p (1- n) (nthcdr 640 words)))))

(defthm fq468-pinned-embedding-weight-region-checks-every-coefficient
  (fq468-embedding-group-codes-valid-p 63 *fq468-pinned-embedding-weight-words*)
  :rule-classes nil)

(local (defun fq468-embedding-lane-code-induct (lane n packed)
  (if (or (zp lane) (zp n))
      packed
    (fq468-embedding-lane-code-induct (1- lane) (1- n) (logtail 10 packed)))))

(local (defthm fq468-embedding-indexed-lane-in-valid-stripe
  (implies (and (natp lane) (natp n) (< lane n) (fq468-embedding-lane-codes-valid-p n packed))
           (not (equal (loghead 10 (logtail (* 10 lane) packed)) 512)))
  :hints (("Goal"
           :induct (fq468-embedding-lane-code-induct lane n packed)
           :in-theory (enable bitops::logtail-of-logtail)))
  :rule-classes nil))

(local (defun fq468-embedding-column-code-induct (column n packed)
  (if (or (zp column) (zp n))
      packed
    (fq468-embedding-column-code-induct (1- column) (1- n) (logtail 640 packed)))))

(local (defthm fq468-embedding-indexed-column-has-valid-lanes
  (implies (and (natp column) (natp n) (< column n) (fq468-embedding-column-codes-valid-p n packed))
           (fq468-embedding-lane-codes-valid-p 64 (acl2::ssv-stripe packed column)))
  :hints (("Goal"
           :induct (fq468-embedding-column-code-induct column n packed)
           :in-theory (e/d (acl2::ssv-stripe bitops::logtail-of-logtail)
                           (fq468-embedding-lane-codes-valid-p acl2::ssv-bits loghead logtail))))
  :rule-classes nil))

(local (defun fq468-embedding-group-code-induct (group n words)
  (if (or (zp group) (zp n))
      words
    (fq468-embedding-group-code-induct (1- group) (1- n) (nthcdr 640 words)))))

(local (defthm fq468-embedding-indexed-group-has-valid-columns
  (implies (and (natp group) (natp n) (< group n) (fq468-embedding-group-codes-valid-p n words))
           (fq468-embedding-column-codes-valid-p 256 (acl2::ssv-region words (* 640 group) 640)))
  :hints (("Goal"
           :induct (fq468-embedding-group-code-induct group n words)
           :in-theory (e/d (acl2::ssv-region)
                           (acl2::ssv-pack-words fq468-embedding-column-codes-valid-p nthcdr take))))
  :rule-classes nil))

(defthm fq468-pinned-embedding-weight-coefficient-is-never-the-reserved-code
  (implies (and (natp group) (< group 63) (natp column) (< column 256) (natp lane) (< lane 64))
           (let* ((packed (acl2::ssv-region *fq468-pinned-embedding-weight-words* (* 640 group) 640))
                  (stripe (acl2::ssv-stripe packed column)))
             (not (equal (loghead 10 (logtail (* 10 lane) stripe)) 512))))
  :hints (("Goal"
           :use (fq468-pinned-embedding-weight-region-checks-every-coefficient
                 (:instance fq468-embedding-indexed-group-has-valid-columns
                   (n 63) (words *fq468-pinned-embedding-weight-words*))
                 (:instance fq468-embedding-indexed-column-has-valid-lanes
                   (n 256) (packed (acl2::ssv-region *fq468-pinned-embedding-weight-words* (* 640 group) 640)))
                 (:instance fq468-embedding-indexed-lane-in-valid-stripe
                   (n 64) (packed (acl2::ssv-stripe
                                    (acl2::ssv-region *fq468-pinned-embedding-weight-words* (* 640 group) 640)
                                    column))))
           :in-theory (disable fq468-embedding-group-codes-valid-p fq468-embedding-column-codes-valid-p
                               fq468-embedding-lane-codes-valid-p acl2::ssv-stripe acl2::ssv-region
                               acl2::ssv-pack-words loghead logtail)
           :do-not-induct t))
  :rule-classes nil)
