(in-package "SV")

(include-book "centaur/sv/svex/4vec" :dir :system
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Ascending array [0:2048] with twelve-bit token IDs. Use the same
; four-state slice argument as the value scratch memory.
(defund fq468-tape-slot-bits (slot tape)
  (4vec-part-select (* 12 (- 2048 (nfix slot))) 12 tape))

(defund fq468-tape-install (slot token tape)
  (4vec-part-install (* 12 (- 2048 (nfix slot))) 12 tape token))

(local
 (defthm fq468-tape-integer-rails
   (implies (integerp value)
            (and (equal (4vec->upper value) value)
                 (equal (4vec->lower value) value)
                 (2vec-p value)
                 (equal (2vec->val value) value)))
   :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(local
 (defthm fq468-tape-parts-outside-the-installed-bits-are-preserved
   (implies (and (natp read-offset) (natp write-offset)
                 (or (<= (+ read-offset 12) write-offset)
                     (<= (+ write-offset 12) read-offset)))
            (equal (4vec-part-select read-offset 12 (4vec-part-install write-offset 12 tape token))
                   (4vec-part-select read-offset 12 tape)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-part-install 4vec-zero-ext
                                     4vec-concat 4vec-rsh 4vec-shift-core))
           (logbitp-reasoning))
   :rule-classes nil))

(local
 (defthm fq468-tape-part-below-the-packed-width
   (implies (and (natp offset) (<= (+ offset 12) 24588))
            (equal (4vec-part-select offset 12 (4vec-concat 24588 tape extra))
                   (4vec-part-select offset 12 tape)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat
                                     4vec-rsh 4vec-shift-core))
           (logbitp-reasoning))
   :rule-classes nil))

(defthm fq468-tape-finite-packing-preserves-every-legal-slot
  (implies (and (natp slot) (< slot 2049))
           (equal (fq468-tape-slot-bits slot (4vec-concat 24588 tape extra))
                  (fq468-tape-slot-bits slot tape)))
  :hints (("Goal" :use ((:instance fq468-tape-part-below-the-packed-width
                                  (offset (* 12 (- 2048 slot)))))
           :in-theory (enable fq468-tape-slot-bits)))
  :rule-classes nil)

(defthm fq468-tape-word-install-updates-exactly-one-slot
  (implies (and (natp slot) (< slot 2049) (natp address) (< address 2049))
           (equal (fq468-tape-slot-bits slot (fq468-tape-install address token tape))
                  (if (equal slot address) (4vec-zero-ext 12 token)
                    (fq468-tape-slot-bits slot tape))))
  :hints (("Goal" :cases ((equal slot address) (< slot address))
           :use ((:instance fq468-tape-parts-outside-the-installed-bits-are-preserved
                            (read-offset (* 12 (- 2048 slot)))
                            (write-offset (* 12 (- 2048 address)))))
           :in-theory (enable fq468-tape-slot-bits fq468-tape-install)))
  :rule-classes nil)
