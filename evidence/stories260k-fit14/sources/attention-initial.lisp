(in-package "ACL2")
(include-book "attention-normalize" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthm s14-unrelated-index-bank-prefix
 (implies (not (equal key (car dst))) (not (equal (list key) (butlast dst 1))))
 :hints (("Goal" :in-theory (enable butlast) :expand ((:free (n) (take n dst))) :do-not-induct t))))
(defthm s14-indexed-scratch-read-ignores-other-banks
 (implies (and (not (eq key (car dst))) (not (member-eq key '(:tape :rom))))
   (equal (tp-read (list key i) (tp-write dst v ram) rom tape) (tp-read (list key i) ram rom tape)))
 :hints (("Goal" :use s14-unrelated-index-bank-prefix
          :in-theory (e/d (s14-scratch-read-after-real-m1-write)
                          (tp-read tp-write last butlast))
          :expand (butlast (list key i) 1) :do-not-induct t)))
(defun s14-body-does-not-write-bank (body bank)
 (if (endp body) t
  (and (not (eq (caadar body) bank)) (s14-body-does-not-write-bank (cdr body) bank))))
(local (defthmd s14-independent-instruction-destination
 (implies (and bank (s14-body-does-not-write-bank body bank))
          (not (equal (caadr (nth i body)) bank)))
 :hints (("Goal" :induct (nth i body) :in-theory (enable s14-body-does-not-write-bank nth)))))
(defthmd s14-m1-decode-and-transaction-preserve-destination-bank
 (equal (car (nth 2 (tp-transaction (tp-decode block i) ram rom tape)))
        (caadr (nth (mod (nfix i) (max 1 (len (cadr block)))) (cadr block))))
 :hints (("Goal" :in-theory (e/d (tp-transaction tp-decode tp-address) (tp-loop-env tp-args tp-value tp-index))
          :do-not-induct t)))
(defthmd s14-unwritten-indexed-bank-survives-entire-reference-block
 (implies (and bank (not (member-eq bank '(:rom :tape))) (s14-body-does-not-write-bank (cadr block) bank))
     (equal (tp-read (list bank q) (tp-run-block n block ram rom tape) rom tape)
            (tp-read (list bank q) ram rom tape)))
 :hints (("Goal" :induct (tp-run-block n block ram rom tape)
          :in-theory (e/d (tp-run-block) (s14-reference-span-is-the-m1-block-suffix tp-decode tp-count
                    tp-transaction tp-write tp-read s14-body-does-not-write-bank)))
         ("Subgoal *1/2" :use ((:instance s14-m1-decode-and-transaction-preserve-destination-bank
                                   (i (- (tp-count block) n)))
             (:instance s14-independent-instruction-destination (body (cadr block))
                     (i (mod (nfix (- (tp-count block) n)) (max 1 (len (cadr block)))))))
          :in-theory (e/d (tp-run-block) (s14-reference-span-is-the-m1-block-suffix tp-decode tp-count
                   tp-transaction tp-write tp-read s14-body-does-not-write-bank s14-scratch-read-after-real-m1-write))
          :do-not-induct t)))
(defun s14-initialize-head (i ram)
 (tp-write (list :sum i) 0 (tp-write (list :max i) -1099511627776 ram)))
(defthmd s14-two-immediate-initialization-transactions
 (implies (natp i)
  (let ((bl (cadr (tp-attend ell pos))))
   (and (equal (tp-transaction (tp-decode bl (* 2 i)) ram rom tape)
              (list :copy '((:immediate -1099511627776)) (list :max i) -1099511627776))
        (equal (tp-transaction (tp-decode bl (+ 1 (* 2 i))) ram rom tape)
              (list :copy '((:immediate 0)) (list :sum i) 0)))))
 :hints (("Goal" :use ((:instance s14-row-major-digits (r i) (cols 2) (j 0))
                       (:instance s14-row-major-digits (r i) (cols 2) (j 1)))
   :in-theory (e/d (tp-attend tp-block tp-transaction tp-decode tp-args tp-address tp-index tp-indices
                    tp-loop-env tp-product tp-value) (tp-read floor mod)) :do-not-induct t)))
(defthmd s14-attention-initializes-this-head
 (implies (natp i)
  (equal (s14-reference-span 2 (* 2 i) (cadr (tp-attend ell pos)) ram rom tape)
         (s14-initialize-head i ram)))
 :hints (("Goal" :use ((:instance s14-two-immediate-initialization-transactions)
                (:instance s14-two-immediate-initialization-transactions
                       (ram (tp-write (list :max i) -1099511627776 ram))))
           :expand ((:free (idx bl st) (s14-reference-span 2 idx bl st rom tape))
                    (:free (idx bl st) (s14-reference-span 1 idx bl st rom tape)))
           :in-theory (e/d (s14-initialize-head) (tp-attend tp-decode tp-transaction tp-read tp-write
                  s14-reference-span s14-scratch-read-after-real-m1-write))
           :do-not-induct t)))
(local (defun s14-head-clear-order (n i ram)
  (if (zp n) ram (s14-head-clear-order (1- n) (1+ i) (s14-initialize-head i ram)))))
(defthmd s14-attention-initialization-erases-every-old-head-sum
 (implies (and (natp n) (natp i) (natp h))
 (let* ((block (cadr (tp-attend ell pos)))
        (out (s14-reference-span (* 2 n) (* 2 i) block ram rom tape)))
  (equal (tp-read (list :sum h) out rom tape)
         (if (and (<= i h) (< h (+ i n))) 0 (tp-read (list :sum h) ram rom tape)))))
 :hints (("Goal" :induct (s14-head-clear-order n i ram)
  :in-theory (disable s14-reference-span tp-read tp-write tp-attend s14-initialize-head))
         ("Subgoal *1/2" :cases ((equal h i))
           :use ((:instance s14-reference-span-split (n 2) (m (* 2 (1- n))) (i (* 2 i))
                                (block (cadr (tp-attend ell pos))))
                 (:instance s14-attention-initializes-this-head))
           :in-theory (e/d (s14-initialize-head) (s14-reference-span tp-read tp-write tp-attend))
           :do-not-induct t)))
(defthm s14-attention-score-blocks-leave-sum-unchanged
 (let ((bls (tp-attend ell pos)))
  (and (equal (tp-count (cadr bls)) 16) (s14-body-does-not-write-bank (cadr (caddr bls)) :sum)
       (s14-body-does-not-write-bank (cadr (cadddr bls)) :sum)
       (s14-body-does-not-write-bank (cadr (car (cddddr bls))) :sum)))
 :hints (("Goal" :in-theory (enable tp-attend tp-block tp-count tp-product s14-body-does-not-write-bank))))
(defun s14-attention-before-prob (ell pos ram rom tape)
 (tp-run-plan (take 5 (tp-attend ell pos)) ram rom tape))
(defthmd s14-attention-initial-state-has-zero-sums-at-the-lut-block
 (implies (and (natp h) (< h 8))
  (equal (tp-read (list :sum h) (s14-attention-before-prob ell pos ram rom tape) rom tape) 0))
 :hints (("Goal"
   :use ((:instance s14-reference-span-is-the-m1-block-suffix (n 16) (block (cadr (tp-attend ell pos)))
          (ram (tp-run-block (tp-count (car (tp-attend ell pos))) (car (tp-attend ell pos)) ram rom tape)))
         (:instance s14-attention-initialization-erases-every-old-head-sum (i 0) (n 8)
          (ram (tp-run-block (tp-count (car (tp-attend ell pos))) (car (tp-attend ell pos)) ram rom tape))))
   :in-theory (e/d (s14-attention-before-prob tp-run-plan s14-unwritten-indexed-bank-survives-entire-reference-block)
              (tp-attend tp-run-block tp-count tp-read s14-reference-span s14-reference-span-is-the-m1-block-suffix
                     s14-body-does-not-write-bank))
   :expand ((:free (bls) (take 5 bls)) (:free (bls) (take 4 bls)) (:free (bls) (take 3 bls))
            (:free (bls) (take 2 bls)) (:free (bls) (take 1 bls)))
   :do-not-induct t)))
