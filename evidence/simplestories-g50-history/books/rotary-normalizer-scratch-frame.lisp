(in-package "SV")

(include-book "rotary-normalizer-scratch-store" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-write-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-rotary-scratch-sampled-accepts (stalls stage slot k envs outs)
  (if (endp stalls)
      t
    (let ((accept (+ k 12 (* 2 (car stalls)))))
      (and (natp (car stalls))
           (fq468-rotary-scratch-write-context stage slot accept envs outs)
           (fq468-projection-scratch-sampled-write
            (fq468-rotary-scratch-output-map stage) (fq468-rotary-scratch-constraints stage)
            (if (equal stage 4) 8 7) accept envs outs)
           (fq468-rotary-scratch-sampled-accepts (cdr stalls) stage (+ 1 slot) (+ 2 accept) envs outs)))))

(defun fq468-rotary-scratch-stored-results (stalls stage slot k mantissas outs)
  (if (endp stalls)
      t
    (let* ((after (+ k 14 (* 2 (car stalls))))
           (rows (if (equal stage 4) 256 128)))
      (and (equal (fq468-projection-scratch-indexed-cell
                   (fq468-rotary-scratch-output-map stage) rows slot after outs)
                  (loghead 16 (nth slot mantissas)))
           (fq468-rotary-scratch-stored-results (cdr stalls) stage (+ 1 slot) after mantissas outs)))))

(defthm fq468-g50-ordered-rotary-normalizer-transfers-store-the-scratch-frame
  (let ((outs (fq468-outputs envs initst))
        (rows (if (equal stage 4) 256 128)))
    (implies (and (natp k) (member-equal stage '(4 5)) (natp slot) (<= (+ slot (len stalls)) rows)
                  (fq468-rotary-scratch-sampled-accepts stalls stage slot k envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls slot k rows exponent mantissas outs))
             (fq468-rotary-scratch-stored-results stalls stage slot k mantissas outs)))
  :hints (("Goal"
           :induct (fq468-rotary-scratch-sampled-accepts stalls stage slot k envs (fq468-outputs envs initst))
           :in-theory (e/d (bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-rotary-scratch-output-map fq468-rotary-scratch-constraints
                            fq468-rotary-scratch-write-context fq468-projection-scratch-sampled-write
                            fq468-projection-scratch-indexed-cell fq468-projection-write-pin fq468-projection-written-result
                            loghead nth unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-accepted-rotary-normalization-stores-the-indexed-scratch-cell
                    (k (+ k 12 (* 2 (car stalls))))
                    (mantissa (loghead 16 (nth slot mantissas))) (exponent (loghead 8 exponent))))
           :do-not-induct t))
  :rule-classes nil)
