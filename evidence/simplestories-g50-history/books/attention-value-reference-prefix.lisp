(in-package "SV")

(include-book "attention-value-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-attention-value-frame-fit-fold (frames head fit)
  (if (endp frames)
      fit
    (fq468-attention-value-frame-fit-fold
     (cdr frames) head
     (fq468-attention-fit-merge fit (fq468-attention-value-frame-reference-fit head (car frames))))))

(defund fq468-attention-reference-value-alignment-exponent (head committed current)
  (fq468-attention-fit-exponent
   (fq468-attention-fit-merge
    (fq468-attention-value-frame-fit-fold committed head (fq468-attention-fit-empty))
    (fq468-attention-value-frame-reference-fit head current))))

(defun fq468-attention-fit-unrevoked-window (n k prefix outs)
  (if (zp n)
      t
    (and (not (fq468-attention-fit-revoked prefix k outs))
         (fq468-attention-fit-unrevoked-window (1- n) (+ 2 k) prefix outs))))

(defthm fq468-attention-reference-prefix-folds-only-the-committed-value-frames
  (implies (and (fq468-attention-fit-unrevoked-window n k prefix outs)
                (fq468-attention-fit-commit-window n k layer head head-pins prefix frames outs))
           (equal (fq468-attention-fit-reference-prefix n k layer head prefix frames fit outs)
                  (fq468-attention-value-frame-fit-fold frames head fit)))
  :hints (("Goal"
           :induct (fq468-attention-fit-reference-prefix n k layer head prefix frames fit outs)
           :in-theory (disable (tau-system) fq468-attention-fit-committed fq468-attention-fit-pending
                               fq468-attention-fit-revoked fq468-attention-fit-commits-layer
                               fq468-attention-fit-merge fq468-attention-value-frame-reference-fit)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-attention-admission-alignment-is-fixed-by-the-live-value-frames
  (let* ((end (+ k (* 2 n)))
         (pending (fq468-attention-value-frame-reference-fit head value-source))
         (exponent (logext 8 (fq468-projection-tile-pin 'target-exponent head-pins end outs))))
    (implies (and (natp n) (natp k)
                  (equal (fq468-attention-fit-committed head-pins k outs) (fq468-attention-fit-empty))
                  (fq468-attention-fit-unrevoked-window n k prefix outs)
                  (fq468-attention-fit-commit-window n k layer head head-pins prefix frames outs)
                  (equal (fq468-attention-fit-pending head-pins end outs) pending)
                  (equal (fq468-projection-tile-pin 'read-valid prefix end outs) 1)
                  (equal exponent
                         (fq468-attention-fit-exponent
                          (fq468-attention-fit-merge (fq468-attention-fit-committed head-pins end outs)
                                                    (fq468-attention-fit-pending head-pins end outs)))))
             (equal exponent (fq468-attention-reference-value-alignment-exponent head frames value-source))))
  :hints (("Goal"
           :use ((:instance fq468-attention-start-fits-the-committed-and-pending-value-frames
                   (layer-head-pins head-pins))
                 (:instance fq468-attention-reference-prefix-folds-only-the-committed-value-frames
                   (fit (fq468-attention-fit-empty))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-attention-reference-value-alignment-exponent))
           :do-not-induct t))
  :rule-classes nil)
