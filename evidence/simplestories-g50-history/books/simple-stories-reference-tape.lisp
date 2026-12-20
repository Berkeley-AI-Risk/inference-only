(in-package "SV")

(include-book "attention-reference-cache-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-zero-kv-reference-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-reference-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-after-attention-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund fq468-simple-stories-reference-query (layer token position hidden image)
  (fq468-rotary-normalizer-oracle-result
   256 (if (equal layer 0)
           (fq468-qk-modeled-rotary-records 1 (fq468-layer-zero-qkv-job-records 1 token image) position image)
         (fq468-successor-reference-query-records layer hidden position image))))

(defund fq468-simple-stories-reference-cache-frames (layer token position hidden image)
  (if (equal layer 0)
      (fq468-layer-zero-reference-kv-frames token position image)
    (let* ((rms (fq468-hidden-rms-reference (* 2 layer) hidden image))
           (keys (fq468-qkv-model-job-rows 2 0 layer 1 128 (cdr rms) (car rms) image))
           (values (fq468-qkv-model-job-rows 2 0 layer 2 128 (cdr rms) (car rms) image)))
      (list (fq468-rotary-normalizer-oracle-result 128 (fq468-key-rotary-model-records keys position image))
            (fq468-kv-oracle-output values)))))

(defthm fq468-simple-stories-reference-cache-frames-give-the-indexed-packed-word
  (let ((frames (fq468-simple-stories-reference-cache-frames layer token position hidden image)))
    (equal (fq468-kv-pending-reference-word head slot
                                           (fq468-kv-model-source nil 0 (first frames))
                                           (fq468-kv-model-source nil 0 (second frames)))
           (if (equal layer 0)
               (fq468-layer-zero-reference-kv-word token position head slot image)
             (fq468-successor-reference-kv-word layer hidden position head slot image))))
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-simple-stories-reference-cache-frames fq468-layer-zero-reference-kv-word
                          fq468-successor-reference-kv-word acl2::car-cons acl2::cdr-cons))
           :do-not-induct t))
  :rule-classes nil)

; The car is the final hidden frame. The cdr contains one chronological
; cache history per layer, with exactly one new entry for this token.
(defun fq468-simple-stories-reference-position (n layer token position hidden histories image)
  (if (zp n)
      (cons hidden nil)
    (let* ((committed (car histories))
           (current (fq468-simple-stories-reference-cache-frames layer token position hidden image))
           (query (fq468-simple-stories-reference-query layer token position hidden image))
           (attention (fq468-attention-reference-cache-history-output query committed current))
           (next (fq468-layer-reference-after-attention layer (cdr hidden) (car hidden)
                                                        (cdr attention) (car attention) image))
           (rest (fq468-simple-stories-reference-position (1- n) (+ 1 layer) token position next
                                                         (cdr histories) image)))
      (cons (car rest) (cons (append committed (list current)) (cdr rest))))))

(defund fq468-simple-stories-reference-greedy (hidden image)
  (let ((final (acl2::fq468-final-rms-reference hidden image)))
    (hc-tuple-id (fq468-head-model-winner (cdr final) (car final) image))))

; The car holds the chronological greedy replies and the cdr holds the
; final layer histories. Reset and CLEAR epochs start with nil histories.
(defun fq468-simple-stories-reference-tape (tokens position histories image)
  (if (endp tokens)
      (cons nil histories)
    (let* ((token (car tokens))
           (result (fq468-simple-stories-reference-position
                    6 0 token position (acl2::ssv-embedding token image) histories image))
           (rest (fq468-simple-stories-reference-tape (cdr tokens) (+ 1 position) (cdr result) image)))
      (cons (cons (fq468-simple-stories-reference-greedy (car result) image) (car rest))
            (cdr rest)))))

(defthm fq468-simple-stories-reference-tape-has-one-reply-per-token
  (equal (len (car (fq468-simple-stories-reference-tape tokens position histories image)))
         (len tokens))
  :hints (("Goal" :induct (fq468-simple-stories-reference-tape tokens position histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-position
                               fq468-simple-stories-reference-greedy acl2::ssv-embedding)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-simple-stories-reference-position-visits-exactly-the-requested-layers
  (equal (len (cdr (fq468-simple-stories-reference-position n layer token position hidden histories image)))
         (nfix n))
  :hints (("Goal" :induct (fq468-simple-stories-reference-position n layer token position hidden histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-cache-frames
                               fq468-simple-stories-reference-query fq468-attention-reference-cache-history-output
                               fq468-layer-reference-after-attention)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defun fq468-simple-stories-cache-histories-extend-one-position (n before after)
  (if (zp n)
      (endp after)
    (and (consp after)
         (equal (len (car after)) (+ 1 (len (car before))))
         (equal (take (len (car before)) (car after)) (list-fix (car before)))
         (fq468-simple-stories-cache-histories-extend-one-position (1- n) (cdr before) (cdr after)))))

(defthm fq468-simple-stories-reference-position-preserves-every-earlier-cache-entry
  (fq468-simple-stories-cache-histories-extend-one-position
   n histories (cdr (fq468-simple-stories-reference-position n layer token position hidden histories image)))
  :hints (("Goal" :induct (fq468-simple-stories-reference-position n layer token position hidden histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-cache-frames
                               fq468-simple-stories-reference-query fq468-attention-reference-cache-history-output
                               fq468-layer-reference-after-attention)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
