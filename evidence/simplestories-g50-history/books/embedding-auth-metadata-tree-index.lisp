(in-package "SV")

(include-book "embedding-auth-metadata-rom"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun fq468-check-metadata-tree (limit high tree)
  (if (zp limit)
      t
    (let ((offset (1- limit)))
      (and (equal (fq468-auth-metadata-tree-lookup offset 7 tree)
                  (fq468-auth-metadata-cell (logapp 8 offset high)))
           (fq468-check-metadata-tree offset high tree))))))

(local (defthm fq468-all-physical-metadata-lookup-tables-match-the-packed-rom
  (and (fq468-check-metadata-tree 256 7 *fq468-metadata-tree-7*)
       (fq468-check-metadata-tree 256 8 *fq468-metadata-tree-8*)
       (fq468-check-metadata-tree 24 9 *fq468-metadata-tree-9*))
  :hints (("Goal" :in-theory (enable fq468-auth-metadata-cell)))
  :rule-classes nil))

(local (defthm fq468-checking-a-tree-covers-every-offset-in-the-range
  (implies (and (natp offset) (< offset limit)
                (natp limit) (fq468-check-metadata-tree limit high tree))
           (equal (fq468-auth-metadata-tree-lookup offset 7 tree)
                  (fq468-auth-metadata-cell (logapp 8 offset high))))
  :hints (("Goal" :induct (fq468-check-metadata-tree limit high tree)
           :in-theory (e/d (fq468-check-metadata-tree)
                           (fq468-auth-metadata-tree-lookup fq468-auth-metadata-cell logapp))))
  :rule-classes nil))

(defthm fq468-metadata-latch-reference-trees-select-the-pinned-rom-cells
  (implies (natp offset)
           (and (implies (< offset 256)
                         (and (equal (fq468-auth-metadata-tree-lookup offset 7 *fq468-metadata-tree-7*)
                                     (fq468-auth-metadata-cell (logapp 8 offset 7)))
                              (equal (fq468-auth-metadata-tree-lookup offset 7 *fq468-metadata-tree-8*)
                                     (fq468-auth-metadata-cell (logapp 8 offset 8)))))
                (implies (< offset 24)
                         (equal (fq468-auth-metadata-tree-lookup offset 7 *fq468-metadata-tree-9*)
                                (fq468-auth-metadata-cell (logapp 8 offset 9))))))
  :hints (("Goal"
           :use (fq468-all-physical-metadata-lookup-tables-match-the-packed-rom
                 (:instance fq468-checking-a-tree-covers-every-offset-in-the-range
                    (limit 256) (high 7) (tree *fq468-metadata-tree-7*))
                 (:instance fq468-checking-a-tree-covers-every-offset-in-the-range
                    (limit 256) (high 8) (tree *fq468-metadata-tree-8*))
                 (:instance fq468-checking-a-tree-covers-every-offset-in-the-range
                    (limit 24) (high 9) (tree *fq468-metadata-tree-9*)))
           :in-theory (disable fq468-check-metadata-tree fq468-auth-metadata-tree-lookup
                               fq468-auth-metadata-cell logapp)
           :do-not-induct t))
  :rule-classes nil)
