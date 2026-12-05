; Relate the fitted exponential table and sum sweep to the executable reference.
(in-package "SV")
(include-book "fitted-trained-layer-head-maxima" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm ts-latt-index-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :rule-classes nil))
(local (defthmd ts-latt-index
 (implies (and (unsigned-byte-p 3 h) (unsigned-byte-p 7 j))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :hints (("Goal" :use (ts-latt-index-bits)
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(defun-sk ts-lprob-entry-agrees-p (pos prior ram tape)
 (forall (head col)
  (implies (ts-latt-point-p head col 0 pos)
   (let ((rom (acl2::stories260k-fixed-rom)))
    (and (equal (logext 48 (ts-ahead-word :max 48 head prior)) (acl2::tp-read (list :max head) ram rom tape))
         (equal (logext 40 (ts-aframe-score head col prior)) (acl2::tp-read (list :score head col) ram rom tape))
         (equal (ts-ahead-word :sum 40 head prior) 0)))))
 :rewrite :direct)

(defun ts-lprob-logical (head col ram tape)
  (acl2::s14-exp-selected-by-score head col ram (acl2::stories260k-fixed-rom) tape))

(local (defthmd ts-lprob-index-is-the-logical-saturated-difference
 (let ((index (s14-exp-index-of (ts-gap-word mx score)))
       (delta (- (logext 48 mx) (logext 40 score))))
   (equal index (max 0 (min 4096 delta))))
 :hints (("Goal" :use ((:instance bitops::signed-byte-p-of-logext (acl2::size 48) (acl2::size1 48) (acl2::i mx))
                       (:instance bitops::signed-byte-p-of-logext (acl2::size 40) (acl2::size1 40) (acl2::i score)))
    :in-theory (e/d (s14-exp-index-of ts-gap-word bitops::cancel-loghead-under-logext acl2::logext-identity
        signed-byte-p integer-range-p max min) (loghead logext)) :do-not-induct t))))

(local (defthmd ts-lprob-positive-logical
 (and (posp (ts-lprob-logical head col ram tape))
      (unsigned-byte-p 31 (ts-lprob-logical head col ram tape))
      (<= (ts-lprob-logical head col ram tape) 1073741824))
 :hints (("Goal" :use ((:instance acl2::s14-m1-fixed-exp-read-is-positive-at-every-legal-index
        (acl2::i (max 0 (min 4096 (acl2::s14-score-difference head col ram (acl2::stories260k-fixed-rom) tape))))
        (acl2::ram ram) (acl2::tape tape)))
    :in-theory (e/d (ts-lprob-logical acl2::s14-exp-selected-by-score acl2::s14-score-difference acl2::s14-m1-op
       acl2::tp-value posp natp unsigned-byte-p integer-range-p min max)
       (acl2::tp-read acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))

(local (defthmd ts-lprob-table-read
 (implies (and (unsigned-byte-p 13 i) (<= i 4096))
  (equal (acl2::tp-read (list :rom :exp 0 0 i) ram (acl2::stories260k-fixed-rom) tape)
         (nth i (exp-words))))
 :hints (("Goal" :use (ts-mass-scan-table-is-the-fixed-reference-exponential s14-exp-legal-model-word)
    :in-theory (union-theories '(acl2::tp-read car-cons cdr-cons acl2::ifix-when-integerp acl2::unsigned-byte-p-forward
       (:e car) (:e cdr) (:e consp) (:e zp) (:e equal) (:e binary-+) nth) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lprob-gap-binary
 (unsigned-byte-p 64 (ts-gap-word mx score))
 :hints (("Goal" :in-theory (enable ts-gap-word bitops::unsigned-byte-p-of-loghead)))))

(defthmd ts-lprob-the-physical-exponential-lookup-is-the-executable-probability
 (implies (and (ts-lprob-entry-agrees-p pos prior ram tape) (ts-latt-point-p head col 0 pos))
   (equal (ts-probs-reference head col prior) (ts-lprob-logical head col ram tape)))
 :hints (("Goal" :use (ts-lprob-entry-agrees-p-necc
    (:instance ts-lprob-table-read (i (s14-exp-index-of (ts-esub-original head col prior))))
    (:instance s14-exp-index-bounds (a (ts-esub-original head col prior)))
    (:instance ts-lprob-gap-binary (mx (ts-ahead-word :max 48 head prior)) (score (ts-aframe-score head col prior)))
    (:instance ts-lprob-index-is-the-logical-saturated-difference
       (mx (ts-ahead-word :max 48 head prior)) (score (ts-aframe-score head col prior))))
  :in-theory (union-theories '(ts-probs-reference ts-elu-ref ts-esub-original ts-aframe-score ts-lprob-logical
       acl2::s14-exp-selected-by-score acl2::s14-score-difference acl2::s14-m1-op acl2::tp-value car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun ts-lprob-denominator (n head ram tape)
  (if (zp n) 0 (+ (ts-lprob-denominator (1- n) head ram tape) (ts-lprob-logical head (1- n) ram tape))))

(local (defun ts-lprob-count (n) (if (zp n) 0 (1+ (ts-lprob-count (1- n))))))

(local (defthmd ts-lprob-denominator-range
 (implies (natp n)
  (and (natp (ts-lprob-denominator n head ram tape))
       (<= (ts-lprob-denominator n head ram tape) (* n 1073741824))))
 :hints (("Goal" :induct (ts-lprob-count n) :in-theory (union-theories '((:induction ts-lprob-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :expand ((ts-lprob-denominator n head ram tape))
    :use ((:instance ts-lprob-positive-logical (col (1- n))))
    :in-theory (union-theories '(natp posp zp distributivity commutativity-of-* (:e binary-*) (:e binary-+) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-lprob-denominator 0 head ram tape))
    :in-theory (union-theories '(natp zp (:e zp) (:e natp) (:e binary-*) (:e <)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-zero-sum
 (implies (and (ts-lprob-entry-agrees-p pos prior ram tape) (unsigned-byte-p 3 head) (unsigned-byte-p 7 pos))
    (equal (ts-ahead-word :sum 40 head prior) 0))
 :hints (("Goal" :use ((:instance ts-lprob-entry-agrees-p-necc (col 0)))
   :in-theory (union-theories '(ts-latt-point-p unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lprob-causal-predecessor
 (implies (and (posp n) (<= n (1+ pos)) (unsigned-byte-p 7 pos) (unsigned-byte-p 3 head))
  (and (ts-latt-point-p head (1- n) 0 pos) (natp (1- n)) (< (1- n) 128) (<= (1- n) (1+ pos))))
 :hints (("Goal" :in-theory (enable ts-latt-point-p natp posp unsigned-byte-p integer-range-p)))))

(defthmd ts-lprob-every-partial-fitted-head-sum-is-the-logical-probability-fold
 (implies (and (ts-lprob-entry-agrees-p pos prior ram tape) (unsigned-byte-p 3 head)
               (unsigned-byte-p 7 pos) (natp n) (<= n (1+ pos)))
  (equal (ts-probs-fold n head prior) (ts-lprob-denominator n head ram tape)))
 :hints (("Goal" :induct (ts-lprob-count n) :in-theory (union-theories '((:induction ts-lprob-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lprob-causal-predecessor
      (:instance ts-lprob-the-physical-exponential-lookup-is-the-executable-probability (col (1- n)))
      (:instance ts-lprob-denominator-range (n (1- n)))
      (:instance ts-lprob-positive-logical (col (1- n)))
      (:instance ts-padd-the-exponential-sum-is-exact-on-the-full-causal-range
         (terms (1- n)) (sum (ts-lprob-denominator (1- n) head ram tape)) (probability (ts-lprob-logical head (1- n) ram tape))))
    :expand ((ts-probs-fold n head prior) (ts-lprob-denominator n head ram tape))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ts-lprob-zero-sum
    :expand ((ts-probs-fold 0 head prior) (ts-lprob-denominator 0 head ram tape))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)))))

(local (defthmd ts-lprob-denominator-width-bound
 (implies (and (posp n) (<= n 128)) (< (* n 1073741824) 274877906944))
 :hints (("Goal" :in-theory (enable posp) :do-not-induct t))))

(local (defthmd ts-lprob-denominator-positive
 (implies (and (posp n) (<= n 128))
  (and (posp (ts-lprob-denominator n head ram tape))
       (unsigned-byte-p 38 (ts-lprob-denominator n head ram tape))))
 :hints (("Goal" :use (ts-lprob-denominator-width-bound ts-lprob-denominator-range (:instance ts-lprob-denominator-range (n (1- n)))
          (:instance ts-lprob-positive-logical (col (1- n))))
    :expand ((ts-lprob-denominator n head ram tape))
    :in-theory (union-theories '(natp posp zp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lprob-the-fitted-value-entry-has-the-executable-probability-and-its-positive-head-sum
 (let* ((span (ts-probs-span pos)) (out (ts-mp-state-at span pins prior))
        (row (logapp 7 col head)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior)
       (ts-lprob-entry-agrees-p pos prior ram tape) (ts-latt-point-p head col 0 pos))
   (and (equal (ts-ard-word :prob row out) (ts-lprob-logical head col ram tape))
        (equal (ts-ahead-word :sum 40 head out) (ts-lprob-denominator (1+ pos) head ram tape))
        (posp (ts-ahead-word :sum 40 head out))
        (unsigned-byte-p 38 (ts-ahead-word :sum 40 head out))
        (ts-resreg-state-p (ts-eprob-point 50 0 0 0 ell pos limit) (nth span pins) out))))
 :hints (("Goal" :use (
     (:instance ts-latt-index (h head) (j col))
     (:instance ts-probs-at-value-sweep-entry-every-causal-probability-and-each-head-sum-match-the-entry-scores
        (probe (logapp 7 col head)) (head-probe head))
     ts-lprob-the-physical-exponential-lookup-is-the-executable-probability
     (:instance ts-lprob-every-partial-fitted-head-sum-is-the-logical-probability-fold (n (1+ pos)))
     (:instance ts-lprob-denominator-positive (n (1+ pos))))
   :in-theory (union-theories '(ts-probs-loop-p ts-rwalk-domain ts-latt-point-p natp posp
      unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
