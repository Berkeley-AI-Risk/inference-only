; Relate the fitted weighted value accumulator and divider to the reference attention output.
(in-package "SV")
(include-book "fitted-trained-layer-probability-fold" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm ts-latt-previous-point-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)) (i (loghead 3 i)) (p (loghead 7 p)))
 (implies (and (ts-latt-point-p h j i p) (not (ts-adot-first h j i)))
  (ts-latt-point-p (ts-adot-h h j i) (ts-adot-j j i p) (ts-adot-i i) p)))
 :rule-classes nil))
(local (defthmd ts-latt-previous-point
 (implies (and (ts-latt-point-p h j i p) (unsigned-byte-p 7 p) (not (ts-adot-first h j i)))
  (ts-latt-point-p (ts-adot-h h j i) (ts-adot-j j i p) (ts-adot-i i) p))
 :hints (("Goal" :use (ts-latt-previous-point-bits)
   :in-theory (union-theories '(ts-latt-point-p acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-latt-bounded-score-point
 (implies (and (ts-latt-point-p h j i pos) (unsigned-byte-p 7 pos)) (ts-adot-bounded h j i pos))
 :hints (("Goal" :in-theory (enable ts-latt-point-p ts-adot-bounded unsigned-byte-p integer-range-p natp)))))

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

(local (defthmd ts-lprob-causal-predecessor
 (implies (and (posp n) (<= n (1+ pos)) (unsigned-byte-p 7 pos) (unsigned-byte-p 3 head))
  (and (ts-latt-point-p head (1- n) 0 pos) (natp (1- n)) (< (1- n) 128) (<= (1- n) (1+ pos))))
 :hints (("Goal" :in-theory (enable ts-latt-point-p natp posp unsigned-byte-p integer-range-p)))))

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

(defun-sk ts-lvalue-entry-agrees-p (ell pos prior ram tape)
 (forall (head col inner)
  (implies (ts-latt-point-p head col inner pos)
   (let ((v (ts-latt-model-cache t head col inner ell ram tape)))
    (and (signed-byte-p 16 v)
         (equal (ts-kbus-original t head col inner ell prior) (loghead 16 v))
         (equal (ts-ard-word :prob (logapp 7 col head) prior) (ts-lprob-logical head col ram tape))
         (equal (ts-ahead-word :sum 40 head prior) (ts-lprob-denominator (1+ pos) head ram tape))))))
 :rewrite :direct)

(defun ts-lvalue-weighted (n head inner ell ram tape)
 (if (zp n) 0
  (let ((col (1- n)))
   (+ (ts-lvalue-weighted col head inner ell ram tape)
      (* (ts-lprob-logical head col ram tape) (ts-latt-model-cache t head col inner ell ram tape))))))

(local (defun ts-lvalue-forward (n col head inner ell ram tape value-mode)
 (if (zp n) 0
  (+ (* (ts-lprob-logical head col ram tape)
        (if value-mode (ts-latt-model-cache t head col inner ell ram tape) 1))
     (ts-lvalue-forward (1- n) (1+ col) head inner ell ram tape value-mode)))))

(local (defun ts-lvalue-scan-induct (n col head inner ell ram tape value-mode acc)
 (if (zp n) acc
  (ts-lvalue-scan-induct (1- n) (1+ col) head inner ell ram tape value-mode
   (+ acc (* (ts-lprob-logical head col ram tape)
             (if value-mode (ts-latt-model-cache t head col inner ell ram tape) 1)))))))

(local (defthmd ts-lvalue-dot-of-executable-pairs
 (implies (integerp acc)
  (equal (acl2::s14-dot-scan (acl2::s14-attention-model-pairs n col head inner ell ram (acl2::stories260k-fixed-rom) tape) acc)
         (+ acc (ts-lvalue-forward n col head inner ell ram tape t))))
 :hints (("Goal" :induct (ts-lvalue-scan-induct n col head inner ell ram tape t acc)
    :in-theory (e/d (acl2::s14-attention-model-pairs acl2::s14-dot-scan acl2::s14-m1-op acl2::tp-value
         ts-lvalue-forward ts-lprob-logical ts-latt-model-cache)
      (acl2::tp-read loghead logtail floor acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(local (defthmd ts-lvalue-sum-of-executable-pairs
 (implies (integerp acc)
  (equal (acl2::s14-probability-scan (acl2::s14-attention-model-pairs n col head inner ell ram (acl2::stories260k-fixed-rom) tape) acc)
         (+ acc (ts-lvalue-forward n col head inner ell ram tape nil))))
 :hints (("Goal" :induct (ts-lvalue-scan-induct n col head inner ell ram tape nil acc)
    :in-theory (e/d (acl2::s14-attention-model-pairs acl2::s14-probability-scan acl2::s14-m1-op acl2::tp-value
         ts-lvalue-forward ts-lprob-logical)
      (acl2::tp-read loghead logtail floor acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(local (defthmd ts-lvalue-reference-last-term
 (implies (and (natp n) (integerp col))
  (equal (ts-lvalue-forward (1+ n) col head inner ell ram tape value-mode)
    (+ (ts-lvalue-forward n col head inner ell ram tape value-mode)
       (* (ts-lprob-logical head (+ n col) ram tape)
          (if value-mode (ts-latt-model-cache t head (+ n col) inner ell ram tape) 1)))))
 :hints (("Goal" :induct (ts-lvalue-forward n col head inner ell ram tape value-mode)
     :in-theory (e/d (ts-lvalue-forward) (ts-lprob-logical ts-latt-model-cache)))
   ("Subgoal *1/1" :expand ((ts-lvalue-forward 1 col head inner ell ram tape value-mode))))))

(local (defthmd ts-lvalue-forward-and-reversed-folds-agree
 (implies (natp n)
  (and (equal (ts-lvalue-forward n 0 head inner ell ram tape nil) (ts-lprob-denominator n head ram tape))
       (equal (ts-lvalue-forward n 0 head inner ell ram tape t) (ts-lvalue-weighted n head inner ell ram tape))))
 :hints (("Goal" :induct (ts-lprob-count n)
    :in-theory (union-theories '((:induction ts-lprob-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-lvalue-reference-last-term (n (1- n)) (col 0) (value-mode t))
      (:instance ts-lvalue-reference-last-term (n (1- n)) (col 0) (value-mode nil)))
    :expand ((ts-lprob-denominator n head ram tape) (ts-lvalue-weighted n head inner ell ram tape))
    :in-theory (e/d (natp posp zp) (ts-lprob-logical ts-latt-model-cache ts-lvalue-forward))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-lprob-denominator ts-lvalue-weighted ts-lvalue-forward natp zp (:e zp)) (theory 'minimal-theory))))))

(defthmd ts-lvalue-causal-model-pairs-give-the-reference-numerator-and-denominator
 (implies (natp n)
  (let* ((rom (acl2::stories260k-fixed-rom)) (pairs (acl2::s14-attention-model-pairs n 0 head inner ell ram rom tape)))
   (and (equal (acl2::s14-dot-scan pairs 0) (ts-lvalue-weighted n head inner ell ram tape))
        (equal (acl2::s14-probability-scan pairs 0) (ts-lprob-denominator n head ram tape)))))
 :hints (("Goal" :use (ts-lvalue-forward-and-reversed-folds-agree
   (:instance ts-lvalue-dot-of-executable-pairs (col 0) (acc 0))
   (:instance ts-lvalue-sum-of-executable-pairs (col 0) (acc 0)))
    :in-theory (union-theories '(acl2::unicity-of-0 fix-of-number (:type-prescription ts-lvalue-forward) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lvalue-signed-modular-add
 (implies (and (integerp acc) (integerp term))
  (equal (loghead 56 (+ (logext 56 acc) term)) (loghead 56 (+ acc term))))
 :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 56) (acl2::x acc) (acl2::y term))
                       (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 56) (acl2::x (logext 56 acc)) (acl2::y term)))
    :in-theory (e/d (bitops::cancel-logext-under-loghead) (loghead logext bitops::loghead-of-+-of-loghead-same)) :do-not-induct t))))

(local (defthmd ts-lvalue-signed-product
 (implies (and (integerp acc) (signed-byte-p 32 prob) (signed-byte-p 16 value))
  (equal (ts-vdot-signed-update (loghead 56 acc) prob (loghead 16 value))
         (loghead 56 (+ acc (* prob value)))))
 :hints (("Goal" :use ((:instance ts-lvalue-signed-modular-add (term (* prob value))))
    :in-theory (e/d (ts-vdot-signed-update bitops::cancel-loghead-under-logext bitops::cancel-logext-under-loghead
        acl2::logext-identity) (loghead logext)) :do-not-induct t))))

(local (defthmd ts-lvalue-probability-encoding
 (and (signed-byte-p 32 (ts-lprob-logical head col ram tape))
      (unsigned-byte-p 32 (ts-lprob-logical head col ram tape)))
 :hints (("Goal" :use ts-lprob-positive-logical
  :in-theory (union-theories '(signed-byte-p unsigned-byte-p integer-range-p (:e expt) (:e <))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lvalue-the-fitted-weighted-fold-encodes-the-executable-numerator
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 3 head)
               (unsigned-byte-p 3 inner) (unsigned-byte-p 7 pos) (natp n) (<= n (1+ pos)))
   (equal (ts-vdot-fold n head inner ell prior) (loghead 56 (ts-lvalue-weighted n head inner ell ram tape))))
 :hints (("Goal" :induct (ts-lprob-count n) :in-theory (union-theories '((:induction ts-lprob-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lprob-causal-predecessor (:instance ts-lvalue-entry-agrees-p-necc (col (1- n)))
        (:instance ts-lvalue-probability-encoding (col (1- n)))
        (:instance ts-lvalue-signed-product (acc (ts-lvalue-weighted (1- n) head inner ell ram tape))
          (prob (ts-lprob-logical head (1- n) ram tape)) (value (ts-latt-model-cache t head (1- n) inner ell ram tape))))
    :expand ((ts-vdot-fold n head inner ell prior) (ts-lvalue-weighted n head inner ell ram tape))
    :in-theory (union-theories '(ts-latt-point-p natp posp zp (:type-prescription ts-lvalue-weighted) (:e unsigned-byte-p))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-vdot-fold 0 head inner ell prior) (ts-lvalue-weighted 0 head inner ell ram tape))
    :in-theory (union-theories '(natp zp (:e zp) (:e loghead)) (theory 'minimal-theory)))))

(local (defun ts-lvalue-pair-range-induct (n col)
 (if (zp n) col (ts-lvalue-pair-range-induct (1- n) (1+ col)))))

(local (defthmd ts-lvalue-the-causal-executable-pairs-are-in-range
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape)
               (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (unsigned-byte-p 7 pos)
               (natp col) (natp n) (<= (+ col n) (1+ pos)))
  (acl2::s14-attention-inputsp (acl2::s14-attention-model-pairs n col head inner ell ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :induct (ts-lvalue-pair-range-induct n col)
   :in-theory (union-theories '((:induction ts-lvalue-pair-range-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lvalue-entry-agrees-p-necc ts-lprob-positive-logical)
    :expand ((acl2::s14-attention-model-pairs n col head inner ell ram (acl2::stories260k-fixed-rom) tape)
     (:free (p v xs) (acl2::s14-attention-inputsp (cons (list p v) xs))))
    :in-theory (e/d (acl2::s14-probability-p acl2::s14-integer-between ts-lprob-logical ts-latt-model-cache ts-latt-point-p
        unsigned-byte-p integer-range-p posp natp zp)
       (acl2::tp-read acl2::s14-exp-selected-by-score acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom) floor))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(acl2::s14-attention-model-pairs acl2::s14-attention-inputsp natp zp (:e zp) (:e consp) (:e endp))
      (theory 'minimal-theory))))))

(local (defthmd ts-lvalue-ratio-qualifiers
 (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (unsigned-byte-p 7 pos))
  (and (natp ell) (natp head) (natp inner) (natp pos) (natp (1+ pos)) (posp (1+ pos)) (<= (1+ pos) 128) (< head 8) (< inner 8) (< pos 128)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(defthmd ts-lvalue-the-executable-attention-ratio-has-the-fitted-widths
 (let* ((rom (acl2::stories260k-fixed-rom)) (row (+ (* 8 head) inner))
        (out (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend ell pos)) ram rom tape))
        (word (acl2::tp-read (list :att row) out rom tape))
        (num (ts-lvalue-weighted (1+ pos) head inner ell ram tape))
        (den (ts-lprob-denominator (1+ pos) head ram tape)))
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape)
               (unsigned-byte-p 3 ell) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (unsigned-byte-p 7 pos)
               (equal (acl2::tp-read (list :sum head) ram rom tape) 0))
   (and (unsigned-byte-p 38 den) (posp den) (signed-byte-p 56 num)
        (signed-byte-p 16 word) (equal word (acl2::s14-m1-op :div num den 0)))))
 :hints (("Goal" :use (ts-lvalue-ratio-qualifiers
      (:instance ts-lprob-denominator-positive (n (1+ pos)))
      (:instance ts-lvalue-the-causal-executable-pairs-are-in-range (col 0) (n (1+ pos)))
      (:instance ts-lvalue-causal-model-pairs-give-the-reference-numerator-and-denominator (n (1+ pos)))
      (:instance acl2::s14-four-real-attention-blocks-produce-positive-sum-and-a16-coordinate
        (acl2::h head) (acl2::k inner) (acl2::ell ell) (acl2::pos pos)
        (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
      (:instance acl2::s14-real-attention-suffix-returns-the-model-ratio (acl2::h head) (acl2::k inner) (acl2::ell ell) (acl2::pos pos)
        (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '((:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lvalue-cache-binary
 (unsigned-byte-p 16 (loghead 16 x))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-lvalue-point-ready
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 7 pos)
                (ts-latt-point-p h j i pos))
  (and (ts-adot-bounded h j i pos) (ts-vdot-input-p h j i ell prior)))
 :hints (("Goal" :use (ts-latt-bounded-score-point
      (:instance ts-lvalue-entry-agrees-p-necc (head h) (col j) (inner i))
      (:instance ts-lvalue-probability-encoding (head h) (col j))
      (:instance ts-lvalue-cache-binary (x (ts-latt-model-cache t h j i ell ram tape))))
    :in-theory (union-theories '(ts-vdot-input-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lvalue-each-weighted-product-input-is-ready
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 7 pos) (ts-latt-point-p h j i pos))
   (ts-vdot-inputs-through h j i ell pos prior))
 :hints (("Goal" :induct (ts-vdot-inputs-through h j i ell pos prior)
   :in-theory (union-theories '((:induction ts-vdot-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :use (ts-lvalue-point-ready)
    :expand ((ts-vdot-inputs-through h j i ell pos prior))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-lvalue-point-ready (:instance ts-latt-previous-point (p pos)))
    :expand ((ts-vdot-inputs-through h j i ell pos prior))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :use (ts-lvalue-point-ready)
    :expand ((ts-vdot-inputs-through h j i ell pos prior))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/4" :use (ts-lvalue-point-ready)
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lvalue-head-ready
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 3 head) (unsigned-byte-p 7 pos))
   (ts-vns-head-ready-p head prior))
 :hints (("Goal" :use ((:instance ts-lvalue-entry-agrees-p-necc (col 0) (inner 0))
      (:instance ts-lprob-denominator-positive (n (1+ pos))))
   :in-theory (union-theories '(ts-latt-point-p ts-vns-head-ready-p unsigned-byte-p integer-range-p posp
      (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lvalue-all-heads-ready
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 7 pos) (natp n) (<= n 8))
  (ts-vns-heads-ready-p n prior))
 :hints (("Goal" :induct (ts-lprob-count n)
   :in-theory (union-theories '((:induction ts-lprob-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-lvalue-head-ready (head (1- n))))
    :expand ((ts-vns-heads-ready-p n prior))
    :in-theory (union-theories '(natp zp posp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-vns-heads-ready-p 0 prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(defthmd ts-lvalue-matching-probabilities-and-cached-values-establish-all-physical-normalizer-inputs
 (implies (and (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 7 pos))
   (and (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior)))
 :hints (("Goal" :use ((:instance ts-lvalue-each-weighted-product-input-is-ready (h 7) (j pos) (i 7))
        (:instance ts-lvalue-all-heads-ready (n 8)))
    :in-theory (union-theories '(ts-latt-point-p (:e natp) (:e unsigned-byte-p) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-lvalue-column-bits
 (let ((col (loghead 6 column)))
  (and (unsigned-byte-p 3 (logtail 3 col)) (unsigned-byte-p 3 (loghead 3 col))
       (equal (+ (* 8 (logtail 3 col)) (loghead 3 col)) col))) :rule-classes nil))
(local (defthmd ts-lvalue-column
 (implies (unsigned-byte-p 6 column)
  (and (unsigned-byte-p 3 (logtail 3 column)) (unsigned-byte-p 3 (loghead 3 column))
       (equal (+ (* 8 (logtail 3 column)) (loghead 3 column)) column)))
 :hints (("Goal" :use ts-lvalue-column-bits
    :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm ts-lvalue-extend-then-select-a-signed-lane
 (equal (logext 16 (logext 64 x)) (logext 16 x)) :rule-classes nil))

(local (defthmd ts-lvalue-divider-result-is-the-reference-signed-lane
 (implies (and (signed-byte-p 56 num) (unsigned-byte-p 38 den) (posp den) (signed-byte-p 16 ref)
               (equal ref (acl2::s14-m1-op :div num den 0)))
  (equal (logext 16 (s14-div-result-word (loghead 64 (logext 56 (loghead 56 num))) den)) ref))
 :hints (("Goal" :use (
      (:instance s14-divider-64-digits-equal-the-pilot-reference (x (loghead 64 num)) (d den))
      (:instance ts-lvalue-extend-then-select-a-signed-lane (x (s14-div-result-word (loghead 64 num) den))))
    :in-theory (e/d (acl2::s14-m1-op acl2::tp-value acl2::logext-identity bitops::cancel-loghead-under-logext
        bitops::unsigned-byte-p-of-loghead car-cons cdr-cons integer-range-p unsigned-byte-p signed-byte-p)
        (logext loghead s14-div-result-word round max))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lvalue-domain
 (implies (ts-vframe-entry-p ell pos limit pins prior) (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-vframe-entry-p ts-rwalk-domain) (theory 'minimal-theory))))))

(defthmd ts-lvalue-at-projection-the-fitted-attention-lane-equals-the-executable-reference
 (let* ((n (+ (ts-vwalk-span pos) 8192)) (out (ts-mp-state-at n pins prior))
        (model (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend ell pos)) ram (acl2::stories260k-fixed-rom) tape))
        (head (logtail 3 column)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-nc-live-window-p n pins prior)
          (ts-lvalue-entry-agrees-p ell pos prior ram tape) (unsigned-byte-p 6 column)
          (equal (ts-rmodel-read :sum head ram tape) 0))
    (and (ts-pair-source-agrees-p 55 column out model tape)
         (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 ell pos limit) (nth n pins) out))))
 :hints (("Goal" :use (ts-lvalue-domain ts-lvalue-column
      ts-lvalue-matching-probabilities-and-cached-values-establish-all-physical-normalizer-inputs
      ts-vnp-all-64-normalized-attention-lanes-reach-the-output-projection-input
      (:instance ts-lvalue-entry-agrees-p-necc (head (logtail 3 column)) (col 0) (inner (loghead 3 column)))
      (:instance ts-lvalue-the-executable-attention-ratio-has-the-fitted-widths (head (logtail 3 column)) (inner (loghead 3 column)))
      (:instance ts-lvalue-the-fitted-weighted-fold-encodes-the-executable-numerator (head (logtail 3 column)) (inner (loghead 3 column)) (n (1+ pos)))
      (:instance ts-lvalue-divider-result-is-the-reference-signed-lane
          (num (ts-lvalue-weighted (1+ pos) (logtail 3 column) (loghead 3 column) ell ram tape))
          (den (ts-lprob-denominator (1+ pos) (logtail 3 column) ram tape))
          (ref (ts-rmodel-read :att column
                 (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend ell pos)) ram (acl2::stories260k-fixed-rom) tape) tape))))
   :in-theory (union-theories '(ts-rmodel-read ts-latt-point-p ts-pair-source-agrees-p
      unsigned-byte-p integer-range-p natp (:e expt) (:e ts-pair-gate-p) (:e ts-pr-input-bank)
      (:e unsigned-byte-p) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
