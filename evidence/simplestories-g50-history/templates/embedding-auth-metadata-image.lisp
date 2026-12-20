(include-book "ssv-spec"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; The packed RTL ROM puts element zero at the most significant end.
(defund fq468-auth-metadata-cell (address)
  (loghead 192 (logtail (* 192 (- 2327 address)) *fq468-auth-metadata-memory*)))

; Each physical cell holds eight consecutive 24-bit records. The service
; places each record in the low 24 bits of the corresponding 32-bit field.
(defun fq468-auth-expand-metadata (records cell)
  (if (zp records)
      0
    (logapp 32 (loghead 24 cell)
            (fq468-auth-expand-metadata (1- records) (logtail 24 cell)))))

(defun fq468-auth-metadata-span (count address)
  (if (zp count)
      nil
    (cons (fq468-auth-expand-metadata 8 (fq468-auth-metadata-cell address))
          (fq468-auth-metadata-span (1- count) (+ 1 address)))))

; Verify every tied embedding header word, including the partial final group.
; The inputs to this equality are independent pinned release files.
(defthm fq468-pinned-embedding-metadata-is-the-expanded-rom
  (equal (fq468-auth-metadata-span 504 1824)
         *fq468-pinned-embedding-metadata-words*)
  :hints (("Goal" :in-theory (enable fq468-auth-metadata-cell)))
  :rule-classes nil)

(local (defun fq468-metadata-span-coordinate (count offset address)
  (if (or (zp count) (zp offset))
      address
    (fq468-metadata-span-coordinate (1- count) (1- offset) (+ 1 address)))))

(local (defthm fq468-indexing-metadata-span-selects-the-address
  (implies (and (natp count) (natp offset) (< offset count) (integerp address))
           (equal (nth offset (fq468-auth-metadata-span count address))
                  (fq468-auth-expand-metadata 8 (fq468-auth-metadata-cell (+ address offset)))))
  :hints (("Goal" :induct (fq468-metadata-span-coordinate count offset address)
           :expand ((fq468-auth-metadata-span count address))
           :in-theory (e/d (fq468-auth-metadata-span nth)
                           (fq468-auth-metadata-cell fq468-auth-expand-metadata))))
  :rule-classes nil))

(defthm fq468-guarded-metadata-rom-decodes-the-pinned-embedding-word
  (implies (and (integerp word) (<= 213744 word) (< word 214248))
           (equal (fq468-auth-expand-metadata 8 (fq468-auth-metadata-cell (- word 211920)))
                  (nth (- word 213744) *fq468-pinned-embedding-metadata-words*)))
  :hints (("Goal"
           :use (fq468-pinned-embedding-metadata-is-the-expanded-rom
                 (:instance fq468-indexing-metadata-span-selects-the-address
                   (count 504) (address 1824) (offset (- word 213744))))
           :in-theory (disable fq468-auth-metadata-span fq468-auth-expand-metadata
                               fq468-auth-metadata-cell nth)
           :do-not-induct t))
  :rule-classes nil)
