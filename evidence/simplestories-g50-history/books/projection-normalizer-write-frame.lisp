(in-package "SV")

(include-book "projection-normalizer-write-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-projection-write-frame-clocks (stalls k envs outs)
  (if (endp stalls)
      t
    (and (natp (car stalls))
         (fq468-projection-write-row-clocks (car stalls) k envs outs)
         (fq468-projection-write-frame-clocks (cdr stalls) (+ k 14 (* 2 (car stalls))) envs outs))))

(defun fq468-projection-write-frame-end (stalls k)
  (if (endp stalls)
      k
    (fq468-projection-write-frame-end (cdr stalls) (+ k 14 (* 2 (car stalls))))))

(defun fq468-projection-modeled-write-frame-transfers (stalls slot k rows candidate mantissas outs)
  (if (endp stalls)
      t
    (let ((accept (+ k 12 (* 2 (car stalls)))))
      (and (equal (fq468-projection-write-pin 'result-valid accept outs) 1)
           (equal (fq468-projection-write-pin 'ready-seen accept outs) 1)
           (equal (fq468-projection-written-result accept outs)
                  (list slot (loghead 16 (nth slot mantissas)) (loghead 8 candidate)
                        (if (equal (+ 1 slot) rows) 1 0)))
           (fq468-projection-modeled-write-frame-transfers
            (cdr stalls) (+ 1 slot) (+ 2 accept) rows candidate mantissas outs)))))

(local (defun fq468-projection-write-frame-progress-induction (stalls slot k)
  (if (endp stalls)
      (list slot k)
    (fq468-projection-write-frame-progress-induction (cdr stalls) (+ 1 slot) (+ k 14 (* 2 (car stalls)))))))

(defthm fq468-g50-projection-modeled-write-frame-retires-its-ordered-mantissas
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (mantissas (acl2::ssv-mantissas values exps candidate))
         (after (fq468-projection-write-frame-end stalls k))
         (cursor (+ slot (len stalls))))
    (implies (and (natp k) (natp slot) (posp rows) (< slot rows) (<= cursor rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-write-frame-clocks stalls k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-state k outs) (list 7 rows slot candidate all-fit 0))
                  (fq468-projection-ram-holds-model-slots rows k records outs)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (acl2::ssv-fits values exps candidate))
             (and (fq468-projection-modeled-write-frame-transfers stalls slot k rows candidate mantissas outs)
                  (equal (fq468-projection-find-state after outs)
                         (if (equal cursor rows) (list 10 rows (1- rows) candidate all-fit 0)
                           (list 7 rows cursor candidate all-fit 0)))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :induct (fq468-projection-write-frame-progress-induction stalls slot k)
           :in-theory (disable fq468-outputs fq468-projection-find-state fq468-projection-write-row-clocks
                               fq468-projection-write-pin fq468-projection-written-result
                               fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                               fq468-projection-ram-holds-model-slots fq468-projection-find-words-in-shift-domain
                               fq468-projection-model-scalar-rows acl2::ssv-fits acl2::ssv-mantissas
                               nth loghead strip-cars strip-cdrs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-projection-modeled-write-row-retires-its-indexed-mantissa
                    (stalls (car stalls))))
           :do-not-induct t))
  :rule-classes nil)
