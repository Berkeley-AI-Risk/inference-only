(in-package "SV")

(include-book "kv-reference-word-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-value-reference-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-score-reference-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-value-reference-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-query-vector-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; Each history entry is (normalized-key normalized-value) for one tape
; position of the layer. Both frames contain an exponent and signed lanes.
(defund fq468-attention-reference-cache-words (head frames)
  (fq468-attention-reference-kv-cache-row
   head (fq468-kv-model-source nil 0 (first frames)) (fq468-kv-model-source nil 0 (second frames))))

(defun fq468-attention-reference-ordered-keys (head history query-exponent)
  (if (endp history)
      nil
    (cons (fq468-attention-reference-key-entry
           query-exponent (fq468-attention-reference-cache-words head (car history)))
          (fq468-attention-reference-ordered-keys head (cdr history) query-exponent))))

(defun fq468-attention-reference-ordered-values (head history)
  (if (endp history)
      nil
    (cons (fq468-attention-reference-kv-row-payload 4 (fq468-attention-reference-cache-words head (car history)))
          (fq468-attention-reference-ordered-values head (cdr history)))))

(defund fq468-attention-reference-value-fit-source (frames)
  (let ((value (second frames)))
    (list nil nil nil nil (cdr value) (logext 8 (car value)))))

(defun fq468-attention-reference-value-fit-sources (history)
  (if (endp history)
      nil
    (cons (fq468-attention-reference-value-fit-source (car history))
          (fq468-attention-reference-value-fit-sources (cdr history)))))

(defund fq468-attention-reference-cache-history-output (query committed current)
  (let* ((history (append committed (list current)))
         (value-frames (fq468-attention-reference-value-fit-sources committed))
         (current-value (fq468-attention-reference-value-fit-source current))
         (exp0 (loghead 8 (fq468-attention-reference-value-alignment-exponent 0 value-frames current-value)))
         (exp1 (loghead 8 (fq468-attention-reference-value-alignment-exponent 1 value-frames current-value)))
         (keys (append (fq468-attention-reference-ordered-keys 0 history (car query))
                       (fq468-attention-reference-ordered-keys 1 history (car query))))
         (vectors (fq468-attention-query-transport-vectors '(nil nil nil nil) 0 (cdr query)))
         (terms (fq468-attention-reference-term-lists keys (len committed) vectors)))
    (fq468-attention-reference-normalized-output
     terms (fq468-attention-reference-ordered-values 0 history)
     (fq468-attention-reference-ordered-values 1 history) exp0 exp1)))

(defthm fq468-reference-value-pass-selects-the-tape-index-in-order
  (implies (and (natp index) (< index (len history)))
           (equal (nth index (fq468-attention-reference-ordered-values head history))
                  (fq468-attention-reference-kv-row-payload
                   4 (fq468-attention-reference-cache-words head (nth index history)))))
  :hints (("Goal" :induct (nth index history)
           :in-theory (e/d (nth) ((tau-system) fq468-attention-reference-cache-words
                                             fq468-attention-reference-kv-row-payload))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-reference-key-pass-selects-the-tape-index-in-order
  (implies (and (natp index) (< index (len history)))
           (equal (nth index (fq468-attention-reference-ordered-keys head history query-exponent))
                  (fq468-attention-reference-key-entry
                   query-exponent (fq468-attention-reference-cache-words head (nth index history)))))
  :hints (("Goal" :induct (nth index history)
           :in-theory (e/d (nth) ((tau-system) fq468-attention-reference-cache-words
                                             fq468-attention-reference-key-entry))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defun fq468-attention-retained-value-history-matches-reference (sources history)
  (if (endp history)
      (endp sources)
    (let ((frame (second (car history))))
      (and (consp sources)
           (equal (fifth (car sources)) (cdr frame))
           (equal (sixth (car sources)) (logext 8 (car frame)))
           (fq468-attention-retained-value-history-matches-reference (cdr sources) (cdr history))))))

(local (defthm fq468-attention-fit-sources-with-the-same-frame-have-the-same-fit
  (implies (and (equal (fifth source) (fifth reference)) (equal (sixth source) (sixth reference)))
           (equal (fq468-attention-value-frame-reference-fit head source)
                  (fq468-attention-value-frame-reference-fit head reference)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory) '(fq468-attention-value-frame-reference-fit))
           :do-not-induct t))
  :rule-classes nil))

(local (defun fq468-attention-reference-value-fit-history-induct (sources history head fit)
  (if (endp history)
      (list sources fit)
    (fq468-attention-reference-value-fit-history-induct
     (cdr sources) (cdr history) head
     (fq468-attention-fit-merge fit (fq468-attention-value-frame-reference-fit head (car sources)))))))

(local (defthm fq468-attention-retained-history-fit-uses-the-reference-value-frames
  (implies (fq468-attention-retained-value-history-matches-reference sources history)
           (equal (fq468-attention-value-frame-fit-fold sources head fit)
                  (fq468-attention-value-frame-fit-fold
                   (fq468-attention-reference-value-fit-sources history) head fit)))
  :hints (("Goal"
           :induct (fq468-attention-reference-value-fit-history-induct sources history head fit)
           :in-theory (disable (tau-system) fq468-attention-value-frame-reference-fit fq468-attention-fit-merge)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-attention-fit-sources-with-the-same-frame-have-the-same-fit
                   (source (car sources)) (reference (fq468-attention-reference-value-fit-source (car history)))))
           :in-theory (enable fq468-attention-reference-value-fit-source)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-alignment-uses-the-ordered-reference-value-frames
  (let* ((current-reference (fq468-attention-reference-value-fit-source current))
         (committed-reference (fq468-attention-reference-value-fit-sources history)))
    (implies (and (fq468-attention-retained-value-history-matches-reference sources history)
                  (equal (fifth pending) (fifth current-reference))
                  (equal (sixth pending) (sixth current-reference)))
             (equal (fq468-attention-reference-value-alignment-exponent head sources pending)
                    (fq468-attention-reference-value-alignment-exponent head committed-reference current-reference))))
  :hints (("Goal"
           :use ((:instance fq468-attention-fit-sources-with-the-same-frame-have-the-same-fit
                   (source pending) (reference (fq468-attention-reference-value-fit-source current)))
                 (:instance fq468-attention-retained-history-fit-uses-the-reference-value-frames
                   (fit (fq468-attention-fit-empty))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq468-attention-reference-value-alignment-exponent))
           :do-not-induct t))
  :rule-classes nil)
