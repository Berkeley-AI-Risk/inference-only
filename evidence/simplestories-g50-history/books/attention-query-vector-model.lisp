(in-package "SV")

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-attention-pack-query-lanes (n lanes)
  (if (zp n)
      0
    (logapp 16 (loghead 16 (car lanes))
            (fq468-attention-pack-query-lanes (1- n) (cdr lanes)))))

(defund fq468-attention-normalized-query-beat (head mantissas)
  (fq468-attention-pack-query-lanes 64 (nthcdr (* 64 (nfix head)) mantissas)))

(defun fq468-attention-query-transport-vectors (gathers head mantissas)
  (if (endp gathers)
      nil
    (cons (fq468-attention-normalized-query-beat head mantissas)
          (fq468-attention-query-transport-vectors (cdr gathers) (+ 1 head) mantissas))))
