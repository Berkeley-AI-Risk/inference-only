(in-package "ACL2")
(include-book "cache-slot-range" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun s14-layer-prefix-plan (n ell pos)
 (if (zp n) nil (append (tp-layer ell pos) (s14-layer-prefix-plan (1- n) (1+ ell) pos))))
(defun s14-run-layer-prefix (n ell pos ram rom tape)
 (if (zp n) ram
   (s14-run-layer-prefix (1- n) (1+ ell) pos (tp-run-plan (tp-layer ell pos) ram rom tape) rom tape)))
(defthmd s14-prefix-layers-are-the-real-m1-subplans
 (implies (and (natp n) (<= n 5))
       (equal (s14-layer-prefix-plan n (- 5 n) pos) (tp-layers n pos)))
 :hints (("Goal" :induct (tp-layers n pos) :in-theory (e/d (s14-layer-prefix-plan tp-layers) (tp-layer append)))))
(defthmd s14-layer-prefix-can-be-split-at-any-layer
 (implies (and (natp n) (natp m) (natp ell))
  (equal (s14-layer-prefix-plan (+ n m) ell pos)
         (append (s14-layer-prefix-plan n ell pos) (s14-layer-prefix-plan m (+ ell n) pos))))
 :hints (("Goal" :induct (s14-layer-prefix-plan n ell pos)
          :in-theory (e/d (s14-layer-prefix-plan) (tp-layer)))
         ("Subgoal *1/2" :expand ((s14-layer-prefix-plan (+ m n) ell pos) (s14-layer-prefix-plan n ell pos)))))
(defthmd s14-executing-a-layer-prefix-matches-the-reference-plan
 (equal (tp-run-plan (s14-layer-prefix-plan n ell pos) ram rom tape)
        (s14-run-layer-prefix n ell pos ram rom tape))
 :hints (("Goal" :induct (s14-run-layer-prefix n ell pos ram rom tape)
          :in-theory (e/d (s14-layer-prefix-plan s14-run-layer-prefix s14-splitting-a-reference-plan-preserves-execution)
                      (tp-layer tp-run-block)))))
(defthmd s14-arbitrary-reference-layer-prefix-continues-the-cache-width-invariant
 (implies (and (natp n) (natp ell) (natp pos) (natp q) (s14-cache-bank-p b)
          (signed-byte-p 16 (tp-read (list b layer time q) ram rom tape)))
    (signed-byte-p 16 (tp-read (list b layer time q) (s14-run-layer-prefix n ell pos ram rom tape) rom tape)))
 :hints (("Goal" :induct (s14-run-layer-prefix n ell pos ram rom tape)
  :in-theory (e/d (s14-run-layer-prefix) (tp-read tp-run-plan tp-layer s14-cache-bank-p signed-byte-p)))
         ("Subgoal *1/2" :use s14-cache-words-are-overwritten-by-a16-or-preserved-through-a-whole-layer
          :do-not-induct t)))
(defun s14-token-prefix-plan (n pos)
 (if (zp n) nil (append (tp-position pos) (s14-token-prefix-plan (1- n) (1+ pos)))))
(defun s14-run-token-prefix (n pos ram rom tape)
 (if (zp n) ram
   (s14-run-token-prefix (1- n) (1+ pos) (tp-run-plan (tp-position pos) ram rom tape) rom tape)))
(defthmd s14-token-prefix-is-the-real-plan-before-its-final-head
 (implies (and (natp n) (integerp pos))
    (equal (tp-plan pos n) (append (s14-token-prefix-plan n pos) (tp-head (+ -1 pos n)))))
 :hints (("Goal" :induct (tp-plan pos n)
           :in-theory (e/d (tp-plan s14-token-prefix-plan) (tp-position tp-head)))))
(defthmd s14-executing-a-token-prefix-matches-the-reference-plan
 (equal (tp-run-plan (s14-token-prefix-plan n pos) ram rom tape) (s14-run-token-prefix n pos ram rom tape))
 :hints (("Goal" :induct (s14-run-token-prefix n pos ram rom tape)
  :in-theory (e/d (s14-token-prefix-plan s14-run-token-prefix s14-splitting-a-reference-plan-preserves-execution)
                  (tp-position tp-run-block)))))
(defthm s14-token-input-and-final-head-do-not-write-cache-words
 (implies (s14-cache-bank-p b)
  (and (s14-plan-does-not-write-bank (take 2 (tp-position pos)) b)
       (s14-plan-does-not-write-bank (tp-head pos) b)))
 :hints (("Goal" :in-theory (e/d (s14-cache-bank-p tp-position tp-head tp-rms tp-block s14-plan-does-not-write-bank
                 s14-body-does-not-write-bank) (tp-layers)))))
(defthmd s14-position-executes-embedding-then-five-real-layers
 (equal (tp-run-plan (tp-position pos) ram rom tape)
        (s14-run-layer-prefix 5 0 pos (tp-run-plan (take 2 (tp-position pos)) ram rom tape) rom tape))
 :hints (("Goal" :use ((:instance s14-prefix-layers-are-the-real-m1-subplans (n 5))
                    (:instance s14-executing-a-layer-prefix-matches-the-reference-plan (n 5) (ell 0)
                          (ram (tp-run-plan (take 2 (tp-position pos)) ram rom tape))))
    :in-theory (e/d (tp-position tp-run-plan s14-splitting-a-reference-plan-preserves-execution)
                (tp-block tp-run-block tp-layers s14-layer-prefix-plan s14-run-layer-prefix tp-count s14-reference-span-is-the-m1-block-suffix))
    :do-not-induct t)))
(defthmd s14-one-token-preserves-every-cache-width
 (implies (and (natp pos) (natp q) (s14-cache-bank-p b) (signed-byte-p 16 (tp-read (list b layer time q) ram rom tape)))
   (signed-byte-p 16 (tp-read (list b layer time q) (tp-run-plan (tp-position pos) ram rom tape) rom tape)))
 :hints (("Goal" :use (s14-position-executes-embedding-then-five-real-layers
              (:instance s14-arbitrary-reference-layer-prefix-continues-the-cache-width-invariant
                        (ell 0) (n 5) (ram (tp-run-plan (take 2 (tp-position pos)) ram rom tape))))
       :in-theory (e/d (s14-any-unwritten-array-survives-a-real-m1-plan s14-cache-bank-p)
                        (tp-read tp-position s14-run-layer-prefix tp-run-plan signed-byte-p s14-plan-does-not-write-bank))
       :do-not-induct t)))
(defthmd s14-any-completed-token-prefix-preserves-cache-widths
 (implies (and (natp n) (natp pos) (natp q) (s14-cache-bank-p b) (signed-byte-p 16 (tp-read (list b layer time q) ram rom tape)))
    (signed-byte-p 16 (tp-read (list b layer time q) (s14-run-token-prefix n pos ram rom tape) rom tape)))
 :hints (("Goal" :induct (s14-run-token-prefix n pos ram rom tape)
     :in-theory (e/d (s14-run-token-prefix s14-one-token-preserves-every-cache-width)
                       (tp-read tp-position tp-run-plan signed-byte-p s14-cache-bank-p)))))
(defun s14-reset-layer-entry (pos ell rom tape)
 (let* ((previous (s14-run-token-prefix pos 0 nil rom tape))
        (embedding (tp-run-plan (take 2 (tp-position pos)) previous rom tape)))
   (s14-run-layer-prefix ell 0 pos embedding rom tape)))
(defthm s14-every-m1-layer-entry-from-empty-ram-has-signed-cache-words
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp q) (s14-cache-bank-p b))
  (signed-byte-p 16 (tp-read (list b layer time q) (s14-reset-layer-entry pos ell rom tape) rom tape)))
 :hints (("Goal" :use ((:instance s14-any-completed-token-prefix-preserves-cache-widths (n pos) (pos 0) (ram nil))
                      (:instance s14-arbitrary-reference-layer-prefix-continues-the-cache-width-invariant
                         (n ell) (ell 0) (ram (tp-run-plan (take 2 (tp-position pos))
                                          (s14-run-token-prefix pos 0 nil rom tape) rom tape))))
       :expand (tp-read (list b layer time q) nil rom tape)
       :in-theory (e/d (s14-reset-layer-entry s14-any-unwritten-array-survives-a-real-m1-plan s14-cache-bank-p)
                    (tp-read tp-position tp-run-plan s14-run-layer-prefix s14-run-token-prefix signed-byte-p s14-plan-does-not-write-bank))
       :do-not-induct t))
 :rule-classes nil)
