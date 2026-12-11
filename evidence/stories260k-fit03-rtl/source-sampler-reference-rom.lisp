(in-package "SV")
(include-book "sampler-mass-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-in-range-entry-of-a-q30-table-is-a-31-bit-word
  (implies (and (natp index) (< index (len table)) (acl2::ts-q30-masses-p table))
    (unsigned-byte-p 31 (nth index table)))
  :hints (("Goal" :induct (nth index table)
           :in-theory (enable nth len acl2::ts-q30-masses-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-sampler-rom-table-has-exactly-4096-entries
  (equal (len acl2::*s03-source-sampling-image*) 4096)
  :hints (("Goal" :in-theory (union-theories '((:e len)) (theory 'minimal-theory))))))

(local (defthmd s03-an-in-range-index-does-not-change-when-fixed-for-sampling-rom
  (implies (unsigned-byte-p 12 index)
    (and (natp index) (equal (nfix index) index) (< index 4096)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(local (defthmd s03-reference-sampler-rom-address-selects-the-first-layer-and-row
  (equal (acl2::tp-read (list :rom :exp 0 0 index) nil rom nil)
         (ifix (nth index (caar (acl2::tp-get :exp rom)))))
  :hints (("Goal" :in-theory (enable acl2::tp-read nth)))))

(local (defthmd s03-integer-fix-keeps-a-31-bit-q30-rom-word
  (implies (unsigned-byte-p 31 word) (equal (ifix word) word))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p ifix)))))

(defthmd s03-the-sample-table-word-at-each-in-range-address-is-the-trained-reference-rom-read
  (implies (unsigned-byte-p 12 index)
    (let ((word (nth index acl2::*s03-source-sampling-image*)))
      (and (equal (acl2::tp-read (list :rom :exp 0 0 index) nil acl2::*s14-trained-rom* nil) word)
           (unsigned-byte-p 31 word))))
  :hints (("Goal"
           :use (s03-an-in-range-index-does-not-change-when-fixed-for-sampling-rom
                 s03-the-sampler-rom-table-has-exactly-4096-entries
                 s03-sampling-image-is-q30
                 acl2::stories260k-fit03-source-sampling-image-matches-the-reference
                 (:instance acl2::nth-of-take (acl2::i index) (acl2::n 4096)
                            (acl2::l (caar (acl2::tp-get :exp acl2::*s14-trained-rom*))))
                 (:instance s03-an-in-range-entry-of-a-q30-table-is-a-31-bit-word
                            (table acl2::*s03-source-sampling-image*))
                 (:instance s03-integer-fix-keeps-a-31-bit-q30-rom-word
                            (word (nth index acl2::*s03-source-sampling-image*))))
           :in-theory (union-theories '(s03-reference-sampler-rom-address-selects-the-first-layer-and-row
                                        (:e nfix) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
