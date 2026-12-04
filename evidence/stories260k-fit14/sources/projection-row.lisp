(in-package "ACL2")
(include-book "model-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(defun s14-reference-span (n i block ram rom tape)
 (if (zp n) ram
   (let ((tx (tp-transaction (tp-decode block i) ram rom tape)))
     (s14-reference-span (1- n) (1+ i) block (tp-write (nth 2 tx) (nth 3 tx) ram) rom tape))))
(defthm s14-reference-span-is-the-m1-block-suffix
 (implies (natp n)
   (equal (tp-run-block n block ram rom tape)
          (s14-reference-span n (- (tp-count block) n) block ram rom tape)))
 :hints (("Goal" :induct (tp-run-block n block ram rom tape)
     :in-theory (e/d (tp-run-block s14-reference-span) (tp-count tp-read tp-write tp-address tp-decode tp-transaction)))))
(local (defthm s14-project-get-put
 (equal (tp-get k (put-assoc-equal j v ram)) (if (equal k j) v (tp-get k ram)))
 :hints (("Goal" :in-theory (enable tp-get)))))
(defthm s14-projection-read-other-vector
 (implies (and (not (equal src dst)) (not (eq src :rom)))
  (equal (tp-read (list src j) (tp-write (list dst r) value ram) rom tape)
         (tp-read (list src j) ram rom tape)))
 :hints (("Goal" :in-theory (enable tp-read tp-write))))
(defthm s14-projection-read-same-coordinate
 (implies (and (not (member-eq dst '(:rom :tape))))
   (equal (tp-read (list dst r) (tp-write (list dst r) value ram) rom tape) (ifix value)))
 :hints (("Goal" :in-theory (enable tp-read tp-write))))
(defthm s14-projection-read-fixed-weight
 (equal (tp-read (list :rom w ell r j) (tp-write (list dst idx) value ram) rom tape)
        (tp-read (list :rom w ell r j) ram rom tape))
 :hints (("Goal" :in-theory (enable tp-read))))
(local (defthm s14-project-all-reads-integer
 (integerp (tp-read addr ram rom tape)) :hints (("Goal" :in-theory (enable tp-read)))
 :rule-classes :type-prescription))
(local (defthm s14-project-mac-integral
 (implies (and (integerp a) (integerp b) (integerp c)) (integerp (s14-m1-op :mac a b c)))
 :hints (("Goal" :in-theory (enable s14-m1-op tp-value))) :rule-classes :type-prescription))
(defun s14-project-terms (n j w src ell r ram rom tape)
 (if (zp n) nil
   (cons (list (tp-read (list :rom w ell r j) ram rom tape)
               (tp-read (list src j) ram rom tape))
         (s14-project-terms (1- n) (1+ j) w src ell r ram rom tape))))
(defthm s14-project-terms-length
 (equal (len (s14-project-terms n j w src ell r ram rom tape)) (nfix n))
 :hints (("Goal" :induct (s14-project-terms n j w src ell r ram rom tape)
   :in-theory (e/d (s14-project-terms) (tp-read)))))
(defthm s14-project-terms-unchanged-by-accumulation
 (implies (and (not (equal src dst)) (not (eq src :rom)))
   (equal (s14-project-terms n j w src ell r (tp-write (list dst idx) value ram) rom tape)
          (s14-project-terms n j w src ell r ram rom tape)))
 :hints (("Goal" :induct (s14-project-terms n j w src ell r ram rom tape)
            :in-theory (e/d (s14-project-terms) (tp-read tp-write)))))
(local (defthmd s14-project-row-major-division
 (implies (and (natp j) (natp r) (posp cols) (< j cols))
  (and (equal (floor (+ (* r cols) j) cols) r)
       (equal (mod (+ (* r cols) j) cols) j)))
 :hints (("Goal" :use ((:instance floor-bounded-by-/ (x j) (y cols))
                        (:instance cancel-floor-+-basic (i r) (x (* r cols)) (y j) (z cols))
                        (:instance cancel-mod-+-basic (i r) (x (* r cols)) (y j) (z cols)))
         :in-theory (e/d (mod) (floor)) :nonlinearp t :do-not-induct t))))
(defthmd s14-projection-mac-at-every-coordinate
 (implies (and (natp r) (natp j) (posp cols) (< j cols) (natp ell) (not (eq src :rom)) (not (eq dst :rom)))
 (let* ((block (cadr (tp-project w src dst rows cols div ell pos)))
        (acc (tp-read (list dst r) ram rom tape))
        (weight (tp-read (list :rom w ell r j) ram rom tape))
        (val (tp-read (list src j) ram rom tape)))
   (equal (tp-transaction (tp-decode block (+ (* r cols) j)) ram rom tape)
          (list :mac (list (list (list dst r) acc) (list (list :rom w ell r j) weight)
                          (list (list src j) val))
                (list dst r) (s14-m1-op :mac acc weight val)))))
 :hints (("Goal" :use s14-project-row-major-division
  :in-theory (e/d (tp-project tp-block tp-decode tp-transaction tp-index tp-args tp-loop-env
                   tp-product tp-address tp-indices tp-value s14-m1-op)
                  (tp-read floor mod))
  :nonlinearp t :do-not-induct t)))
(local (defun s14-project-row-induction (n j w src dst ell r ram rom tape)
 (declare (xargs :measure (nfix n)))
 (if (zp n) ram
   (let ((value (s14-m1-op :mac (tp-read (list dst r) ram rom tape)
                                (tp-read (list :rom w ell r j) ram rom tape)
                                (tp-read (list src j) ram rom tape))))
    (s14-project-row-induction (1- n) (1+ j) w src dst ell r
                               (tp-write (list dst r) value ram) rom tape)))))
(defthmd s14-project-row-span-equals-the-reference-dot
 (implies (and (natp n) (natp j) (natp ell) (natp r) (posp cols) (<= (+ j n) cols)
               (not (eq src dst)) (not (eq src :rom)) (not (member-eq dst '(:rom :tape))))
 (let* ((block (cadr (tp-project w src dst rows cols div ell pos)))
        (state (s14-reference-span n (+ (* r cols) j) block ram rom tape))
        (pairs (s14-project-terms n j w src ell r ram rom tape))
        (acc (tp-read (list dst r) ram rom tape)))
  (equal (tp-read (list dst r) state rom tape) (s14-dot-scan pairs acc))))
 :hints (("Goal" :induct (s14-project-row-induction n j w src dst ell r ram rom tape)
          :in-theory (e/d (s14-projection-mac-at-every-coordinate s14-project-terms
                           s14-dot-scan s14-reference-span)
                  (tp-project tp-read tp-write tp-decode tp-transaction s14-m1-op)))
         ("Subgoal *1/2" :use ((:instance s14-projection-mac-at-every-coordinate))
          :expand ((:free (idx bl) (s14-reference-span n idx bl ram rom tape))
                                (s14-project-terms n j w src ell r ram rom tape))
          :in-theory (e/d (s14-dot-scan s14-projection-mac-at-every-coordinate)
               (tp-project tp-read tp-write tp-decode tp-transaction s14-m1-op
                s14-project-terms s14-reference-span)))))
(defthm s14-real-m1-projection-row-prefix-fits-the-40-bit-bank
 (let ((pairs (s14-project-terms n 0 w src ell r ram rom tape)))
  (implies (and (natp ell) (natp r) (natp n) (posp cols) (<= n cols) (<= cols 172)
            (not (eq src dst)) (not (eq src :rom)) (not (member-eq dst '(:rom :tape)))
            (equal (tp-read (list dst r) ram rom tape) 0)
            (s14-dot-inputsp pairs 10 16))
    (let* ((bl (cadr (tp-project w src dst rows cols div ell pos)))
           (state (s14-reference-span n (* r cols) bl ram rom tape))
           (result (tp-read (list dst r) state rom tape)))
     (and (equal result (s14-dot-scan pairs 0))
          (s14-mag-at-most result 2885681152) (signed-byte-p 33 result) (signed-byte-p 40 result)
          (implies (<= n 64) (s14-mag-at-most result 1073741824))))))
 :hints (("Goal" :use ((:instance s14-project-row-span-equals-the-reference-dot (j 0))
                        (:instance s14-m1-w10-a16-projection-and-tied-logit-prefixes-fit
                          (pairs (s14-project-terms n 0 w src ell r ram rom tape))))
          :in-theory (e/d (s14-project-terms-length) (s14-project-terms s14-mag-at-most s14-dot-inputsp
                 signed-byte-p s14-reference-span tp-project s14-dot-scan tp-read))
          :do-not-induct t))
 :rule-classes nil)
