(in-package "SV")

(include-book "projection-scratch-normalizer-store" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-projection-write-accept-clock (offset stalls k)
  (if (or (zp offset) (endp stalls))
      (+ k 12 (* 2 (car stalls)))
    (fq468-projection-write-accept-clock (1- offset) (cdr stalls) (+ k 14 (* 2 (car stalls))))))

(local (defun fq468-projection-indexed-transfer-induction (offset stalls slot k)
  (if (or (zp offset) (endp stalls))
      (list slot k)
    (fq468-projection-indexed-transfer-induction
     (1- offset) (cdr stalls) (+ 1 slot) (+ k 14 (* 2 (car stalls)))))))

(defthm fq468-projection-indexed-normalizer-transfer-supplies-its-physical-scratch-sample
  (let* ((rows (if (equal stage 1) 256 128))
         (slot (+ start-slot offset))
         (accept (fq468-projection-write-accept-clock offset stalls k)))
    (implies (and (natp offset) (< offset (len stalls)) (natp start-slot) (natp k)
                  (fq468-projection-qkv-sampled-accepts stalls stage start-slot k envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls start-slot k rows exponent mantissas outs))
             (and (natp accept)
                  (equal (fq468-projection-write-pin 'result-valid accept outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen accept outs) 1)
                  (equal (fq468-projection-written-result accept outs)
                         (list slot (loghead 16 (nth slot mantissas)) (loghead 8 exponent)
                               (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-projection-qkv-scratch-write-context stage slot accept envs outs)
                  (fq468-projection-scratch-sampled-write
                   (fq468-projection-qkv-scratch-map stage) (fq468-projection-qkv-scratch-constraints stage)
                   (if (equal stage 1) 8 7) accept envs outs))))
  :hints (("Goal"
           :induct (fq468-projection-indexed-transfer-induction offset stalls start-slot k)
           :in-theory (disable fq468-projection-qkv-scratch-write-context fq468-projection-scratch-sampled-write
                               fq468-projection-qkv-scratch-map fq468-projection-qkv-scratch-constraints
                               fq468-projection-write-pin fq468-projection-written-result nth loghead)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((:free (stage) (fq468-projection-qkv-sampled-accepts stalls stage start-slot k envs outs))
                    (:free (rows)
                     (fq468-projection-modeled-write-frame-transfers stalls start-slot k rows exponent mantissas outs)))
           :do-not-induct t))
  :rule-classes nil)
