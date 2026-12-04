(in-package "ACL2")
(include-book "projection-output" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(defthmd s14-row-major-digits
 (implies (and (natp j) (natp r) (posp cols) (< j cols))
  (and (equal (floor (+ (* r cols) j) cols) r)
       (equal (mod (+ (* r cols) j) cols) j)))
 :hints (("Goal" :use ((:instance floor-bounded-by-/ (x j) (y cols))
                        (:instance cancel-floor-+-basic (i r) (x (* r cols)) (y j) (z cols))
                        (:instance cancel-mod-+-basic (i r) (x (* r cols)) (y j) (z cols)))
         :in-theory (e/d (mod) (floor)) :nonlinearp t :do-not-induct t)))
(local (defthm s14-post-get-put
 (equal (tp-get k (put-assoc-equal j v ram)) (if (equal k j) v (tp-get k ram)))
 :hints (("Goal" :in-theory (enable tp-get)))))
(defthm s14-vector-read-ignores-scalar-store
 (implies (not (eq key :rom))
  (equal (tp-read (list key q) (tp-write (list scalar) value ram) rom tape)
         (tp-read (list key q) ram rom tape)))
 :hints (("Goal" :in-theory (enable tp-read tp-write))))
(defthm s14-scalar-read-after-scalar-store
 (implies (not (member-eq key '(:tape :rom)))
  (equal (tp-read (list key) (tp-write (list key) value ram) rom tape) (ifix value)))
 :hints (("Goal" :in-theory (enable tp-read tp-write))))
(defthm s14-rounded-m1-ratio-is-an-integer
 (implies (and (integerp x) (integerp d)) (integerp (s14-m1-op :div x d 0)))
 :hints (("Goal" :in-theory (enable s14-m1-op tp-value)))
 :rule-classes :type-prescription)
(local (defthm s14-post-read-integral (integerp (tp-read addr ram rom tape))
 :hints (("Goal" :in-theory (enable tp-read))) :rule-classes :type-prescription))
(defun s14-saturated-ratio (x div)
 (s14-m1-op :sat (s14-m1-op :div x div 0) 0 0))
(defthm s14-saturated-ratio-always-a16
 (implies (and (integerp x) (integerp div)) (signed-byte-p 16 (s14-saturated-ratio x div)))
 :hints (("Goal" :use ((:instance s14-m1-sat-producing-an-a16-value (value (s14-m1-op :div x div 0))))
  :in-theory (e/d (s14-saturated-ratio) (s14-m1-op signed-byte-p)))))
(defthmd s14-projection-quantization-at-every-row
 (implies (and (natp r) (integerp div) (not (member-eq dst '(:rom :tape))))
 (let* ((block (caddr (tp-project w src dst rows cols div ell pos)))
        (dot (tp-read (list dst r) ram rom tape)) (ratio (s14-m1-op :div dot div 0)))
  (equal (s14-reference-span 2 (* 2 r) block ram rom tape)
         (tp-write (list dst r) (s14-saturated-ratio dot div) (tp-write '(:a) ratio ram)))))
 :hints (("Goal" :use ((:instance s14-row-major-digits (cols 2) (j 0))
                       (:instance s14-row-major-digits (cols 2) (j 1)))
       :expand ((:free (i b st) (s14-reference-span 2 i b st rom tape))
                (:free (i b st) (s14-reference-span 1 i b st rom tape)))
       :in-theory (e/d (s14-saturated-ratio s14-m1-op tp-value tp-project tp-block
               tp-transaction tp-decode tp-count tp-args tp-loop-env tp-address tp-indices tp-index tp-product)
                     (tp-read tp-write mod floor round)) :do-not-induct t)))
(defthmd s14-projection-quantizer-affects-one-coordinate
 (implies (and (natp r) (integerp div) (not (member-eq dst '(:rom :tape))))
 (let* ((block (caddr (tp-project w src dst rows cols div ell pos))) (base (tp-read (list dst q) ram rom tape)))
  (equal (tp-read (list dst q) (s14-reference-span 2 (* 2 r) block ram rom tape) rom tape)
         (if (equal q r) (s14-saturated-ratio base div) base))))
 :hints (("Goal" :cases ((equal q r)) :use s14-projection-quantization-at-every-row
   :in-theory (e/d (s14-saturated-ratio s14-m1-op tp-value)
                   (tp-project tp-read tp-write s14-reference-span floor round)) :do-not-induct t)))
(local (defun s14-post-rows-induction (n r block ram rom tape)
 (if (zp n) ram
   (s14-post-rows-induction (1- n) (1+ r) block
                     (s14-reference-span 2 (* 2 r) block ram rom tape) rom tape))))
(defthmd s14-quantization-block-normalizes-every-coordinate
 (implies (and (natp n) (natp r) (natp q) (integerp div) (not (member-eq dst '(:rom :tape))))
  (let* ((block (caddr (tp-project w src dst rows cols div ell pos))) (base (tp-read (list dst q) ram rom tape))
         (out (s14-reference-span (* 2 n) (* 2 r) block ram rom tape)))
   (equal (tp-read (list dst q) out rom tape)
          (if (and (<= r q) (< q (+ r n))) (s14-saturated-ratio base div) base))))
 :hints (("Goal" :induct (s14-post-rows-induction n r
               (caddr (tp-project w src dst rows cols div ell pos)) ram rom tape)
          :in-theory (disable s14-reference-span tp-project tp-read s14-saturated-ratio))
         ("Subgoal *1/2" :cases ((equal q r))
           :use ((:instance s14-reference-span-split (n 2) (m (* 2 (1- n))) (i (* 2 r))
                            (block (caddr (tp-project w src dst rows cols div ell pos))))
                 (:instance s14-projection-quantizer-affects-one-coordinate))
           :in-theory (disable s14-reference-span tp-project tp-read s14-saturated-ratio)
           :do-not-induct t)))
(local (defthmd s14-last-block-of-project
 (let* ((bls (tp-project w src dst rows cols div ell pos)) (post (caddr bls)))
   (equal (tp-run-plan bls ram rom tape)
          (tp-run-block (tp-count post) post (tp-run-plan (take 2 bls) ram rom tape) rom tape)))
 :hints (("Goal" :in-theory (e/d (tp-run-plan tp-project tp-block) (tp-run-block tp-count))))))
(defthm s14-complete-real-m1-projection-produces-saturated-dot
 (implies (and (natp q) (natp ell) (natp rows) (< q rows) (posp cols) (integerp div)
               (not (eq src dst)) (not (eq src :rom)) (not (member-eq dst '(:rom :tape))))
  (let* ((project (tp-project w src dst rows cols div ell pos))
         (out (tp-run-plan project ram rom tape)) (value (tp-read (list dst q) out rom tape))
         (pairs (s14-project-terms cols 0 w src ell q ram rom tape)) (dot (s14-dot-scan pairs 0)))
    (and (equal value (s14-saturated-ratio dot div)) (signed-byte-p 16 value)
         (implies (and (<= cols 172) (s14-dot-inputsp pairs 10 16))
                  (and (signed-byte-p 33 dot) (signed-byte-p 40 dot))))))
 :hints (("Goal"
  :use (s14-last-block-of-project s14-real-clear-and-mac-blocks-equal-zero-seeded-dot
        (:instance s14-quantization-block-normalizes-every-coordinate (n rows) (r 0)
           (ram (tp-run-plan (take 2 (tp-project w src dst rows cols div ell pos)) ram rom tape)))
        (:instance s14-m1-w10-a16-projection-and-tied-logit-prefixes-fit
          (pairs (s14-project-terms cols 0 w src ell q ram rom tape))))
  :in-theory (e/d (s14-reference-span-is-the-m1-block-suffix s14-project-clear-and-mac-counts
                      s14-project-terms-length s14-saturated-ratio-always-a16)
                  (tp-run-block tp-run-plan tp-count tp-project s14-reference-span s14-project-terms
                   s14-saturated-ratio s14-dot-scan s14-dot-inputsp signed-byte-p tp-read))
  :do-not-induct t))
 :rule-classes nil)
