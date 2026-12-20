(in-package "SV")

(include-book "attention-exp-lut-image-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-exp-low-rom-word (index memory)
  (loghead 32 (logtail (* 32 (- 4095 (nfix index))) memory)))

(defund fq468-attention-exp-table-word (index)
  (if (equal index 4096)
      *fq468-attention-exp-endpoint*
    (fq468-attention-exp-low-rom-word index *fq468-attention-exp-low-rom*)))

(local (defun fq468-attention-exp-packed-words-legal (count memory)
  (if (zp count)
      t
    (let ((word (loghead 32 memory)))
      (and (posp word) (<= word 1073741824)
           (fq468-attention-exp-packed-words-legal (1- count) (logtail 32 memory)))))))

(local (defun fq468-attention-exp-word-by-offset-induct (offset count memory)
  (if (zp offset)
      (list count memory)
    (fq468-attention-exp-word-by-offset-induct (1- offset) (1- count) (logtail 32 memory)))))

(local (defthm fq468-attention-exp-legal-packed-image-has-legal-indexed-words
  (let ((word (loghead 32 (logtail (* 32 offset) memory))))
    (implies (and (natp offset) (integerp count) (< offset count)
                  (fq468-attention-exp-packed-words-legal count memory))
             (and (posp word) (<= word 1073741824))))
  :hints (("Goal"
           :induct (fq468-attention-exp-word-by-offset-induct offset count memory)
           :in-theory (e/d (bitops::logtail-of-logtail) ((tau-system) loghead logtail))))
  :rule-classes nil))

(local (defthm fq468-attention-exp-pinned-rom-words-are-legal
  (and (fq468-attention-exp-packed-words-legal 4096 *fq468-attention-exp-low-rom*)
       (posp *fq468-attention-exp-endpoint*)
       (<= *fq468-attention-exp-endpoint* 1073741824))
  :hints (("Goal" :in-theory '(posp (:executable-counterpart fq468-attention-exp-packed-words-legal)
                                  (:executable-counterpart <) (:executable-counterpart integerp))))
  :rule-classes nil))

(defthm fq468-attention-exp-pinned-table-word-is-positive-q30
  (let ((word (fq468-attention-exp-table-word index)))
    (implies (and (natp index) (<= index 4096))
             (and (posp word) (<= word 1073741824) (unsigned-byte-p 31 word))))
  :hints (("Goal"
           :use (fq468-attention-exp-pinned-rom-words-are-legal
                 (:instance fq468-attention-exp-legal-packed-image-has-legal-indexed-words
                   (offset (- 4095 index)) (count 4096) (memory *fq468-attention-exp-low-rom*)))
           :in-theory
           (e/d (fq468-attention-exp-table-word fq468-attention-exp-low-rom-word
                 unsigned-byte-p acl2::integer-range-p)
                ((tau-system) fq468-attention-exp-packed-words-legal loghead logtail))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
