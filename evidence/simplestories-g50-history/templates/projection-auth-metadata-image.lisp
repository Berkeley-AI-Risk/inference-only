(include-book "embedding-auth-metadata-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The raw model image and the board's packed metadata ROM are pinned
; independently. The projection records occupy the first 1824 ROM cells.
(defthm fq468-pinned-projection-metadata-matches-the-expanded-board-rom
  (equal (fq468-auth-metadata-span 1824 0)
         *fq468-pinned-projection-metadata-words*)
  :hints (("Goal" :in-theory (enable fq468-auth-metadata-cell)))
  :rule-classes nil)

(local (defun fq468-projection-metadata-span-index-induct (count index first)
  (if (or (zp count) (zp index))
      first
    (fq468-projection-metadata-span-index-induct (1- count) (1- index) (+ 1 first)))))

(local (defthm fq468-projection-metadata-span-index-selects-the-address
  (implies (and (natp count) (natp index) (< index count) (natp first))
           (equal (nth index (fq468-auth-metadata-span count first))
                  (fq468-auth-expand-metadata 8 (fq468-auth-metadata-cell (+ first index)))))
  :hints (("Goal" :induct (fq468-projection-metadata-span-index-induct count index first)
           :expand ((fq468-auth-metadata-span count first))
           :in-theory (e/d (fq468-auth-metadata-span nth)
                           (fq468-auth-expand-metadata fq468-auth-metadata-cell))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defthm fq468-projection-metadata-rom-decodes-the-pinned-model-address
  (implies (and (natp word) (<= 211920 word) (< word 213744))
           (equal (fq468-auth-expand-metadata 8 (fq468-auth-metadata-cell (- word 211920)))
                  (nth (- word 211920) *fq468-pinned-projection-metadata-words*)))
  :hints (("Goal"
           :use (fq468-pinned-projection-metadata-matches-the-expanded-board-rom
                 (:instance fq468-projection-metadata-span-index-selects-the-address
                   (count 1824) (first 0) (index (- word 211920))))
           :in-theory (disable fq468-auth-metadata-span fq468-auth-expand-metadata
                               fq468-auth-metadata-cell nth)
           :do-not-induct t))
  :rule-classes nil)
