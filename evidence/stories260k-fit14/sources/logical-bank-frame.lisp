(in-package "ACL2")
(include-book "attention-initial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthm s14-two-cells-have-positive-prefix-length
 (implies (consp (cdr addr)) (< 1 (len addr))) :hints (("Goal" :expand ((len addr) (len (cdr addr)))))
 :rule-classes :linear))
(local (defthm s14-address-bank-prefix-disjoint
 (implies (and (consp (cdr addr)) (not (equal (car addr) (car dst))))
          (not (equal (butlast addr 1) (butlast dst 1))))
 :hints (("Goal" :in-theory (enable butlast) :expand ((:free (n) (take n addr)) (:free (m) (take m dst)) (len (cdr addr)))
          :do-not-induct t))))
(defthmd s14-read-an-indexed-bank-survives-different-bank-write
 (implies (and (consp (cdr addr)) (not (eq (car addr) (car dst))) (not (member-eq (car addr) '(:rom :tape))))
   (equal (tp-read addr (tp-write dst value ram) rom tape) (tp-read addr ram rom tape)))
 :hints (("Goal" :use s14-address-bank-prefix-disjoint
          :in-theory (e/d (s14-scratch-read-after-real-m1-write) (tp-read tp-write last butlast))
          :do-not-induct t)))
(local (defthmd s14-bank-free-body-has-no-selected-banked-writes
 (implies (and bank (s14-body-does-not-write-bank body bank)) (not (eq (caadr (nth idx body)) bank)))
 :hints (("Goal" :induct (nth idx body) :in-theory (enable s14-body-does-not-write-bank nth)))))
(defthmd s14-any-unwritten-array-survives-an-entire-m1-block
 (implies (and (consp (cdr addr)) (car addr) (not (member-eq (car addr) '(:rom :tape)))
               (s14-body-does-not-write-bank (cadr block) (car addr)))
   (equal (tp-read addr (tp-run-block n block ram rom tape) rom tape) (tp-read addr ram rom tape)))
 :hints (("Goal" :induct (tp-run-block n block ram rom tape)
          :in-theory (e/d (tp-run-block) (s14-reference-span-is-the-m1-block-suffix tp-decode tp-count
                              tp-transaction tp-write tp-read s14-body-does-not-write-bank)))
         ("Subgoal *1/2"
          :use ((:instance s14-m1-decode-and-transaction-preserve-destination-bank (i (- (tp-count block) n)))
                (:instance s14-bank-free-body-has-no-selected-banked-writes (body (cadr block)) (bank (car addr))
                             (idx (mod (nfix (- (tp-count block) n)) (max 1 (len (cadr block)))))))
          :in-theory (e/d (tp-run-block s14-read-an-indexed-bank-survives-different-bank-write)
              (s14-reference-span-is-the-m1-block-suffix tp-read tp-write tp-decode tp-transaction tp-count
               s14-body-does-not-write-bank s14-scratch-read-after-real-m1-write))
          :do-not-induct t)))
(defun s14-plan-does-not-write-bank (plan bank)
 (if (endp plan) t
    (and (s14-body-does-not-write-bank (cadar plan) bank) (s14-plan-does-not-write-bank (cdr plan) bank))))
(defthmd s14-any-unwritten-array-survives-a-real-m1-plan
 (implies (and (consp (cdr addr)) (car addr) (not (member-eq (car addr) '(:rom :tape)))
               (s14-plan-does-not-write-bank plan (car addr)))
   (equal (tp-read addr (tp-run-plan plan ram rom tape) rom tape) (tp-read addr ram rom tape)))
 :hints (("Goal" :induct (tp-run-plan plan ram rom tape)
  :in-theory (e/d (tp-run-plan s14-plan-does-not-write-bank s14-any-unwritten-array-survives-an-entire-m1-block)
        (tp-run-block tp-count tp-read s14-body-does-not-write-bank s14-reference-span-is-the-m1-block-suffix)))))
(defthmd s14-splitting-a-reference-plan-preserves-execution
 (equal (tp-run-plan (append p q) ram rom tape) (tp-run-plan q (tp-run-plan p ram rom tape) rom tape))
 :hints (("Goal" :induct (tp-run-plan p ram rom tape)
          :in-theory (e/d (tp-run-plan) (tp-run-block tp-count s14-reference-span-is-the-m1-block-suffix)))))
