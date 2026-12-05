(in-package "SV")
(include-book "fitted-trained-attention-probability-and-sum-sweep" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-pt-end (pos) (+ (ts-gt-end pos) (ts-probs-span pos)))
(defun ts-pt-origin (pos limit pins prior tape)
 (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (ts-pt-end pos) pins prior)))
(local (defthmd ts-pt-times
 (implies (ts-pt-origin pos limit pins prior tape)
   (and (ts-rwalk-domain 0 pos limit) (natp (ts-gt-end pos)) (natp (ts-probs-span pos))
        (natp (ts-pt-end pos)) (<= (ts-gt-end pos) (ts-pt-end pos)) (unsigned-byte-p 7 pos)))
 :hints (("Goal" :in-theory (e/d (ts-pt-origin ts-pt-end ts-gt-end ts-gt-start ts-kwalk-tape-entry-p ts-awalk-span
    ts-scale-span ts-probs-span ts-rwalk-domain natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-pt-plus-zero
 (implies (natp k) (and (equal (+ 0 k) k) (equal (+ k 0) k)))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-pt-loop-entry
 (let ((k (ts-gt-end pos)))
  (implies (ts-pt-origin pos limit pins prior tape)
    (and (ts-gt-origin pos limit pins prior tape)
       (ts-probs-loop-p 0 pos limit (nthcdr k pins) (ts-mp-state-at k pins prior)))))
 :hints (("Goal" :use (ts-pt-times ts-scale-the-original-trained-tape-reaches-the-exponential-loop
  (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (ts-gt-end pos)) (n (ts-pt-end pos)))
  (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-gt-end pos)) (n (ts-probs-span pos))))
 :in-theory (union-theories '(ts-pt-origin ts-gt-origin ts-probs-loop-p ts-gt-end ts-gt-start ts-pt-end ts-scale-point ts-eprob-point ts-pt-plus-zero
   acl2::nth-of-nthcdr acl2::nfix-when-natp (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-pt-row-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)))
 (and (unsigned-byte-p 10 (logapp 7 col head)) (unsigned-byte-p 4 head)
   (equal (loghead 7 (logapp 7 col head)) col) (equal (logtail 7 (logapp 7 col head)) head))) :rule-classes nil))
(local (defthmd ts-pt-row
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col))
  (and (unsigned-byte-p 10 (logapp 7 col head)) (unsigned-byte-p 4 head)
   (equal (loghead 7 (logapp 7 col head)) col) (equal (logtail 7 (logapp 7 col head)) head)))
 :hints (("Goal" :use ((:instance ts-pt-row-bits (h head) (c col))) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-pt-scaled-width
 (unsigned-byte-p 40 (ts-scw-scaled v))
 :hints (("Goal" :in-theory (enable ts-scw-scaled bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-pt-mask48 (unsigned-byte-p 48 (loghead 48 v))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-pt-maximum-width
 (unsigned-byte-p 48 (ts-gt-max-fold n head pos ram tape pins prior))
 :hints (("Goal" :expand ((ts-gt-max-fold n head pos ram tape pins prior))
   :in-theory (union-theories '(ts-hmax-word ts-pt-mask48 (:e ts-ahinit-value) (:e unsigned-byte-p)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pt-original-inputs
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-cell-coordinates-p head col 0 pos limit)
       (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
   (ts-probs-inputs head col (ts-mp-state-at (ts-gt-end pos) pins prior)))
 :hints (("Goal" :use (ts-pt-loop-entry ts-pt-row
    (:instance ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop (probe (logapp 7 col head)) (ram nil))
    (:instance ts-pt-scaled-width (v (ts-atape-fold 8 head col pos nil tape pins prior)))
    (:instance ts-pt-maximum-width (n (1+ pos)) (ram nil)))
 :in-theory (union-theories '(ts-cell-coordinates-p ts-probs-inputs ts-hmax-inputs (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-pt-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (limit (loghead 7 e)))
 (implies (ts-cell-coordinates-p head col 0 pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) 0 pos limit))))) :rule-classes nil))
(local (defthmd ts-pt-bounds
 (implies (ts-cell-coordinates-p head col 0 pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) 0 pos limit))))
 :hints (("Goal" :use ((:instance ts-pt-bounds-bits (h head) (c col) (p pos) (e limit))) :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-pt-enumerate (head col pos)
 (declare (xargs :measure (+ (* 128 (nfix head)) (nfix col)) :hints (("Goal" :in-theory (enable ts-aclr-first ts-aclr-prev-head ts-aclr-prev-col natp zp nfix)))))
 (if (and (natp head) (natp col) (natp pos) (< pos 128) (not (ts-aclr-first head col)))
   (1+ (ts-pt-enumerate (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) pos)) 0)))
(local (defthmd ts-pt-all-inputs
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-cell-coordinates-p head col 0 pos limit) (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
 (ts-probs-inputs-through head col pos (ts-mp-state-at (ts-gt-end pos) pins prior)))
 :hints (("Goal" :induct (ts-pt-enumerate head col pos) :in-theory (union-theories '((:induction ts-pt-enumerate)) (theory 'minimal-theory)))
 ("Subgoal *1/1" :use (ts-pt-bounds ts-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/2" :use (ts-pt-bounds ts-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/3" :use (ts-pt-bounds ts-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/4" :use (ts-pt-bounds ts-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/5" :use (ts-pt-bounds ts-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/6" :use (ts-pt-bounds ts-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defun ts-pt-probability (head col pos ram tape pins prior)
 (nth (min 4096 (nfix (ts-gap-original head col pos ram tape pins prior))) (exp-words)))
(defun ts-pt-denominator (n head pos ram tape pins prior)
 (if (zp n) 0 (+ (ts-pt-denominator (1- n) head pos ram tape pins prior) (ts-pt-probability head (1- n) pos ram tape pins prior))))
(local (fgl::def-fgl-thm ts-pt-difference-index-bits
 (implies (unsigned-byte-p 31 gap)
   (and (equal (s14-exp-index-of (loghead 64 gap)) (min 4096 (nfix gap)))
        (unsigned-byte-p 13 (min 4096 (nfix gap))) (<= (min 4096 (nfix gap)) 4096))) :rule-classes nil))
(local (defthmd ts-pt-gap-at-entry
 (let ((st (ts-mp-state-at (ts-gt-end pos) pins prior)))
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
     (ts-cell-coordinates-p head col 0 pos limit))
  (equal (ts-probs-reference head col st) (ts-pt-probability head col pos ram tape pins prior))))
 :hints (("Goal" :use (ts-pt-loop-entry
   ts-gap-the-physical-maximum-minus-score-agrees-with-the-original-tape-at-exponential-entry
   ts-gap-each-trained-maximum-minus-causal-score-is-a-nonnegative-31-bit-integer
   (:instance ts-pt-difference-index-bits (gap (ts-gap-original head col pos ram tape pins prior))))
  :in-theory (union-theories '(ts-probs-reference ts-pt-probability ts-elu-ref ts-esub-original ts-gap-word ts-gap-physical
    ts-cell-coordinates-p ts-rwalk-domain natp unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pt-every-reference-probability-is-positive-and-at-most-2-to-the-30
 (and (unsigned-byte-p 31 (ts-pt-probability head col pos ram tape pins prior))
      (posp (ts-pt-probability head col pos ram tape pins prior)) (<= (ts-pt-probability head col pos ram tape pins prior) 1073741824))
 :hints (("Goal" :use ((:instance s14-exp-legal-model-word (i (min 4096 (nfix (ts-gap-original head col pos ram tape pins prior))))))
  :in-theory (e/d (ts-pt-probability unsigned-byte-p integer-range-p min nfix) (ts-gap-original exp-words nth))
   :do-not-induct t)))
(local (defun ts-pt-count (n) (if (zp n) 0 (1+ (ts-pt-count (1- n))))))
(local (defthmd ts-pt-denominator-range
 (implies (natp n)
 (and (natp (ts-pt-denominator n head pos ram tape pins prior)) (<= (ts-pt-denominator n head pos ram tape pins prior) (* n 1073741824))))
 :hints (("Goal" :induct (ts-pt-count n) :in-theory (union-theories '((:induction ts-pt-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :expand ((ts-pt-denominator n head pos ram tape pins prior))
   :use ((:instance ts-pt-every-reference-probability-is-positive-and-at-most-2-to-the-30 (col (1- n))))
   :in-theory (union-theories '(natp posp zp distributivity commutativity-of-* (:e binary-*) (:e binary-+) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-pt-denominator 0 head pos ram tape pins prior))
   :in-theory (union-theories '(natp zp (:e zp) (:e natp) (:e binary-*) (:e <)) (theory 'minimal-theory))))))

(local (defthmd ts-pt-fold-index
 (implies (and (posp n) (<= n (1+ pos)) (ts-rwalk-domain 0 pos limit) (unsigned-byte-p 3 head))
   (and (natp (1- n)) (<= (1- n) (1+ pos)) (< (1- n) 128) (ts-cell-coordinates-p head (1- n) 0 pos limit)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p ts-rwalk-domain natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-pt-base-sum
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior) (unsigned-byte-p 3 head))
 (equal (ts-ahead-word :sum 40 head (ts-mp-state-at (ts-gt-end pos) pins prior)) 0))
 :hints (("Goal" :use (ts-pt-loop-entry (:instance ts-pt-row (col 0))
    (:instance ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop (probe 0) (ram nil)))
 :in-theory (union-theories '((:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pt-fold-agrees
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
       (unsigned-byte-p 3 head) (natp n) (<= n (1+ pos)))
  (equal (ts-probs-fold n head (ts-mp-state-at (ts-gt-end pos) pins prior)) (ts-pt-denominator n head pos ram tape pins prior)))
 :hints (("Goal" :induct (ts-pt-count n) :in-theory (union-theories '((:induction ts-pt-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-pt-times ts-pt-fold-index (:instance ts-pt-gap-at-entry (col (1- n)))
    (:instance ts-pt-denominator-range (n (1- n)))
    (:instance ts-pt-every-reference-probability-is-positive-and-at-most-2-to-the-30 (col (1- n)))
    (:instance ts-padd-the-exponential-sum-is-exact-on-the-full-causal-range
      (terms (1- n)) (sum (ts-pt-denominator (1- n) head pos ram tape pins prior)) (probability (ts-pt-probability head (1- n) pos ram tape pins prior))))
  :expand ((:free (st) (ts-probs-fold n head st)) (ts-pt-denominator n head pos ram tape pins prior))
   :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :use ts-pt-base-sum
  :expand ((:free (st) (ts-probs-fold 0 head st)) (ts-pt-denominator 0 head pos ram tape pins prior))
  :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-pt-link
 (implies (ts-pt-origin pos limit pins prior tape)
 (let* ((k (ts-gt-end pos)) (j (ts-probs-span pos)) (end (ts-pt-end pos)))
  (and (equal (nth j (nthcdr k pins)) (nth end pins))
       (equal (ts-mp-state-at j (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at end pins prior))
       (posp (1+ pos)) (natp (1+ pos)) (<= (1+ pos) 128))))
 :hints (("Goal" :use ts-pt-times :in-theory (union-theories '(ts-pt-end ts-rwalk-domain posp natp zp
   unsigned-byte-p integer-range-p (:e expt) acl2::nth-of-nthcdr acl2::nfix-when-natp
   ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state commutativity-of-+ (:e nfix) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pt-coordinates
 (implies (and (ts-pt-origin pos limit pins prior tape) (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
  (and (ts-cell-coordinates-p head col 0 pos limit) (ts-cell-coordinates-p 7 pos 0 pos limit) (< head 8)))
 :hints (("Goal" :use ts-pt-times :in-theory (union-theories '(ts-cell-coordinates-p unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pt-small-scaled-denominator-bound
 (implies (and (posp n) (<= n 128))
   (< (* n 1073741824) 274877906944))
 :hints (("Goal" :in-theory (enable posp) :do-not-induct t))))
(local (defthmd ts-pt-denominator-positive
 (implies (and (posp n) (<= n 128))
  (and (posp (ts-pt-denominator n head pos ram tape pins prior))
       (unsigned-byte-p 38 (ts-pt-denominator n head pos ram tape pins prior))))
 :hints (("Goal" :use (ts-pt-small-scaled-denominator-bound ts-pt-denominator-range (:instance ts-pt-denominator-range (n (1- n)))
        (:instance ts-pt-every-reference-probability-is-positive-and-at-most-2-to-the-30 (col (1- n))))
  :expand ((ts-pt-denominator n head pos ram tape pins prior))
  :in-theory (union-theories '(natp posp zp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
 (let ((end (ts-pt-end pos)) (row (logapp 7 col head))
       (mass (ts-pt-probability head col pos ram tape pins prior)) (den (ts-pt-denominator (1+ pos) head pos ram tape pins prior)))
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
       (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
    (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior))
         (equal (ts-ard-word :prob row (ts-mp-state-at end pins prior)) mass)
         (equal (ts-ahead-word :sum 40 head (ts-mp-state-at end pins prior)) den)
         (unsigned-byte-p 31 mass) (posp mass) (posp den) (unsigned-byte-p 38 den))))
 :hints (("Goal" :use (ts-pt-loop-entry ts-pt-row ts-pt-link ts-pt-coordinates ts-pt-gap-at-entry
    (:instance ts-pt-all-inputs (head 7) (col pos)) (:instance ts-pt-fold-agrees (n (1+ pos)))
    (:instance ts-pt-denominator-positive (n (1+ pos))) ts-pt-every-reference-probability-is-positive-and-at-most-2-to-the-30
    (:instance ts-probs-at-value-sweep-entry-every-causal-probability-and-each-head-sum-match-the-entry-scores
       (ell 0) (probe (logapp 7 col head)) (head-probe head)
       (pins (nthcdr (ts-gt-end pos) pins)) (prior (ts-mp-state-at (ts-gt-end pos) pins prior))))
  :in-theory (union-theories '(posp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-pt-first-position-has-no-earlier-keys
 (ts-atape-prior-keys-p 7 0 7 0 pins prior)
 :hints (("Goal" :expand ((:free (h i) (ts-atape-prior-keys-p h 0 i 0 pins prior)))
  :in-theory (union-theories '(ts-atape-prior-keys-p ts-atape-prior-key-p (:e ts-adot-bounded)
   (:e ts-adot-first) (:e ts-adot-h) (:e ts-adot-j) (:e ts-adot-i) (:e equal)) (theory 'minimal-theory))
  :do-not-induct t))))
(local (defthmd ts-pt-gap-zero
 (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 3 head))
  (equal (ts-gap-original head 0 0 ram tape pins prior) 0))
 :hints (("Goal" :use ((:instance ts-pt-loop-entry (pos 0))
    ts-pt-first-position-has-no-earlier-keys
    ts-gap-the-first-token-supplies-zero-difference-in-every-head
    (:instance ts-gap-the-physical-maximum-minus-score-agrees-with-the-original-tape-at-exponential-entry
      (pos 0) (col 0)))
  :in-theory (union-theories '(ts-gt-origin (:e ts-gt-end) (:e ts-probs-span)
    (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pt-first-mass
 (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 3 head))
  (equal (ts-pt-probability head 0 0 ram tape pins prior) 1073741824))
 :hints (("Goal" :use ts-pt-gap-zero
  :in-theory (union-theories '(ts-pt-probability (:e nfix) (:e min) (:e nth) (:e exp-words) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pt-all-eight-heads-store-exact-unit-mass-at-the-first-token
 (let ((state (ts-mp-state-at 112024 pins prior)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 3 head))
    (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 0 0 limit) (nth 112024 pins) state)
         (equal (ts-ard-word :prob (logapp 7 0 head) state) 1073741824)
         (equal (ts-ahead-word :sum 40 head state) 1073741824))))
 :hints (("Goal" :use (ts-pt-first-position-has-no-earlier-keys (:instance ts-pt-first-mass (ram nil))
    (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
     (pos 0) (col 0) (ram nil)))
  :expand ((ts-pt-denominator 1 head 0 nil tape pins prior) (ts-pt-denominator 0 head 0 nil tape pins prior))
  :in-theory (union-theories '((:e ts-pt-end) (:e unsigned-byte-p) (:e zp) (:e <) (:e binary-+)
   (:e equal) (:e natp) (:e posp) (:e nfix)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
