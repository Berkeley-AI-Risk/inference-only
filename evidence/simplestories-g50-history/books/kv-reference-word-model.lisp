(in-package "SV")

(include-book "centaur/sv/svex/4vec" :dir :system
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-write-data-address (head word)
  (logapp 2 word head))

(defun fq468-kv-write-reference-lanes (count lane address values)
  (if (zp count)
      0
    (logapp 16 (nth (logapp 4 lane address) values)
            (fq468-kv-write-reference-lanes (1- count) (+ 1 lane) address values))))

(defund fq468-kv-write-reference-data (head word keys values key-exponents value-exponents)
  (cond ((< word 8)
         (fq468-kv-write-reference-lanes
          16 0 (fq468-kv-write-data-address head word) (if (< word 4) keys values)))
        ((equal word 8)
         (logapp 8 (logtail (* 8 head) key-exponents)
                 (loghead 8 (logtail (* 8 head) value-exponents))))
        (t 0)))

(defund fq468-kv-committed-pack-four-words (w0 w1 w2 w3)
  (4vec-concat 256 w0
   (4vec-concat 256 w1
    (4vec-concat 256 w2 (4vec-concat 256 w3 0)))))

(defund fq468-kv-model-source (stalls write normalized)
  (list stalls write (car normalized) (cdr normalized)))

(defund fq468-kv-write-model-exponents (source)
  (let ((code (loghead 8 (third source))))
    (logapp 8 code code)))

(defund fq468-kv-pending-reference-word (head slot key-source value-source)
  (fq468-kv-write-reference-data
   head slot (fourth key-source) (fourth value-source)
   (fq468-kv-write-model-exponents key-source)
   (fq468-kv-write-model-exponents value-source)))

(defund fq468-kv-pending-reference-vector (head first-slot key-source value-source)
  (fq468-kv-committed-pack-four-words
   (fq468-kv-pending-reference-word head first-slot key-source value-source)
   (fq468-kv-pending-reference-word head (+ 1 first-slot) key-source value-source)
   (fq468-kv-pending-reference-word head (+ 2 first-slot) key-source value-source)
   (fq468-kv-pending-reference-word head (+ 3 first-slot) key-source value-source)))

(defund fq468-attention-reference-kv-cache-row (head keys values)
  (list (fq468-kv-pending-reference-word head 0 keys values)
        (fq468-kv-pending-reference-word head 1 keys values)
        (fq468-kv-pending-reference-word head 2 keys values)
        (fq468-kv-pending-reference-word head 3 keys values)
        (fq468-kv-pending-reference-word head 4 keys values)
        (fq468-kv-pending-reference-word head 5 keys values)
        (fq468-kv-pending-reference-word head 6 keys values)
        (fq468-kv-pending-reference-word head 7 keys values)
        (fq468-kv-pending-reference-word head 8 keys values)))

(defund fq468-attention-reference-kv-row-payload (first-slot words)
  (list (fq468-kv-committed-pack-four-words
         (nth first-slot words) (nth (+ 1 first-slot) words)
         (nth (+ 2 first-slot) words) (nth (+ 3 first-slot) words))
        (4vec-part-select (if (equal first-slot 4) 8 0) 8 (nth 8 words))))

(defund fq468-attention-reference-key-entry (query-exponent words)
  (let ((payload (fq468-attention-reference-kv-row-payload 0 words)))
    (list nil nil (first payload)
          (loghead 8 (+ (logext 8 query-exponent) (logext 8 (second payload)) -3)))))
