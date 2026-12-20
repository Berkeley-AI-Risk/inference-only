(in-package "SV")

(include-book "embedding-memory-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-q2-push (count valid)
  (if (and (not (equal count 2)) (equal valid 1)) 1 0))

(defun fq468-q2-pop (count ready)
  (if (and (not (equal count 0)) (equal ready 1)) 1 0))

(defun fq468-q2-next-pointer (pointer advance)
  (if (equal advance 1) (- 1 pointer) pointer))

(defund fq468-q2-ring-ok (count wr rd)
  (and (natp count) (<= count 2)
       (unsigned-byte-p 1 wr) (unsigned-byte-p 1 rd)
       (equal wr (if (equal count 1) (- 1 rd) rd))))

(defun fq468-q2-slot (width slot mem)
  (4vec-part-select (if (equal slot 0) width 0) width mem))

(defun fq468-q2-view (count rd first second)
  (let ((head (if (equal rd 0) first second))
        (tail (if (equal rd 0) second first)))
    (cond ((equal count 0) nil)
          ((equal count 1) (list head))
          (t (list head tail)))))

(defun fq468-q2-list-step (pending push pop incoming)
  (append (if (equal pop 1) (cdr pending) pending)
          (if (equal push 1) (list incoming) nil)))

; The cells need no initial value when the FIFO is empty.
(defthm fq468-q2-ring-step-preserves-ordered-pending-records
  (let* ((push (fq468-q2-push count valid))
         (pop (fq468-q2-pop count ready))
         (next-count (+ (- count pop) push))
         (next-wr (fq468-q2-next-pointer wr push))
         (next-rd (fq468-q2-next-pointer rd pop))
         (next-first (if (and (equal push 1) (equal wr 0)) incoming first))
         (next-second (if (and (equal push 1) (equal wr 1)) incoming second)))
    (implies (and (fq468-q2-ring-ok count wr rd)
                  (unsigned-byte-p 1 valid) (unsigned-byte-p 1 ready))
             (and (fq468-q2-ring-ok next-count next-wr next-rd)
                  (equal (fq468-q2-view next-count next-rd next-first next-second)
                         (fq468-q2-list-step (fq468-q2-view count rd first second) push pop incoming)))))
  :hints (("Goal" :cases ((equal count 0) (equal count 1) (equal rd 0)
                          (equal valid 1) (equal ready 1))
           :in-theory (enable fq468-q2-ring-ok fq468-q2-push fq468-q2-pop fq468-q2-next-pointer
                              fq468-q2-view fq468-q2-list-step unsigned-byte-p integer-range-p)))
  :rule-classes nil)
