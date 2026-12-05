; Follow matching query/key/value inputs through the fitted probability sweep to the value entry.
(in-package "SV")
(include-book "fitted-trained-layer-attention-output" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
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

(local (defthmd ts-latt-binary-query
 (unsigned-byte-p 40 (loghead 40 x))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (fgl::def-fgl-thm ts-latt-index-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :rule-classes nil))
(local (defthmd ts-latt-index
 (implies (and (unsigned-byte-p 3 h) (unsigned-byte-p 7 j))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :hints (("Goal" :use (ts-latt-index-bits)
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-lscale-domain
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp (ts-awalk-span pos)) (natp (ts-scale-span pos))
       (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-lscale-origin-p ts-aslot-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span
        natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-resreg-state-p))))))

(local (defthmd ts-lscale-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lscale-enter-scaling
 (let ((n (ts-awalk-span pos)))
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
   (ts-cell-loop-p ell pos limit (nthcdr n pins) (ts-mp-state-at n pins prior))))
 :hints (("Goal" :use (ts-lscale-domain
      (:instance ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer (head 0))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-awalk-span pos)) (n (ts-scale-span pos))))
   :in-theory (union-theories '(ts-lscale-origin-p ts-cell-loop-p ts-scale-point ts-lscale-first-pin
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:e unsigned-byte-p) (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lscale-maximum-bits
 (unsigned-byte-p 48 (ts-ahinit-value :max))
 :hints (("Goal" :in-theory (union-theories '((:e ts-ahinit-value) (:e unsigned-byte-p)) (theory 'minimal-theory))))))
(local (defthmd ts-lscale-grid-point
 (let ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
   (ts-hmax-inputs head col out)))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-maximum-bits
     ts-latt-the-fitted-score-matrix-matches-the-executable-dot-products
     ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer
     (:instance ts-latt-binary-query (x (acl2::s14-dot-scan
       (acl2::s14-score-terms 8 0 head col ell ram (acl2::stories260k-fixed-rom) tape) 0))))
  :in-theory (union-theories '(ts-lscale-origin-p ts-latt-point-p ts-hmax-inputs ts-aframe-score (:e unsigned-byte-p) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lscale-grid-through
 (let ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
   (ts-grid-inputs-through head col pos out)))
 :hints (("Goal" :induct (ts-grid-inputs-through head col pos (ts-mp-state-at (ts-awalk-span pos) pins prior))
     :in-theory (union-theories '((:induction ts-grid-inputs-through)) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use (ts-lscale-grid-point ts-lscale-domain)
    :expand ((:free (st) (ts-grid-inputs-through head col pos st)))
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/2" :use (ts-lscale-grid-point ts-lscale-domain
       (:instance ts-latt-previous-point (h head) (j col) (i 0) (p pos)))
    :expand ((:free (st) (ts-grid-inputs-through head col pos st)))
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p ts-adot-first ts-adot-h ts-adot-i ts-adot-j
       natp unsigned-byte-p integer-range-p (:e expt) (:e zp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/3" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/4" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/5" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/6" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/7" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-lprob-scale-span (pos) (+ (ts-awalk-span pos) (ts-scale-span pos)))
(defun ts-lprob-layer-span (pos) (+ (ts-lprob-scale-span pos) (ts-probs-span pos)))
(defun ts-lprob-layer-origin-p (ell pos limit pins prior ram tape)
 (and (ts-lscale-origin-p ell pos limit pins prior ram tape)
      (ts-nc-live-window-p (ts-lprob-layer-span pos) pins prior)))

(local (defthmd ts-lprob-original-time
 (implies (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
    (and (ts-rwalk-domain ell pos limit) (natp (ts-lprob-scale-span pos)) (natp (ts-probs-span pos))
         (natp (ts-lprob-layer-span pos))))
 :hints (("Goal" :use (ts-lscale-domain)
    :in-theory (e/d (ts-lprob-layer-origin-p ts-rwalk-domain ts-lprob-scale-span ts-lprob-layer-span ts-probs-span natp unsigned-byte-p integer-range-p)
      (ts-lscale-origin-p ts-nc-live-window-p))))))

(local (defthmd ts-lprob-exponential-coordinate
 (equal (ts-scale-point 47 0 0 0 ell pos limit) (ts-eprob-point 47 0 0 0 ell pos limit))
 :hints (("Goal" :in-theory (enable ts-eprob-point ts-scale-point)))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(defthmd ts-lprob-the-scaling-clock-history-reaches-the-original-fitted-probability-loop
 (let ((n (ts-lprob-scale-span pos)))
 (implies (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
   (ts-probs-loop-p ell pos limit (nthcdr n pins) (ts-mp-state-at n pins prior))))
 :hints (("Goal" :use (ts-lprob-original-time ts-lprob-exponential-coordinate
    (:instance ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller (head 0))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lprob-scale-span pos)) (n (ts-probs-span pos))))
   :in-theory (union-theories '(ts-lprob-layer-origin-p ts-lprob-layer-span ts-lprob-scale-span
      ts-lprob-suffix-first-pin ts-probs-loop-p natp (:e natp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun-sk ts-lprob-initial-reference-heads-p (ram tape)
 (forall (head)
  (implies (unsigned-byte-p 3 head) (ts-lmax-initial-reference-p head ram tape)))
 :rewrite :direct)

(defthmd ts-lprob-the-scaling-clock-history-establishes-the-reference-probability-inputs
 (let* ((n (ts-lprob-scale-span pos)) (out (ts-mp-state-at n pins prior))
        (reference (ts-lscale-reference-after ell pos ram tape)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape))
    (ts-lprob-entry-agrees-p pos out reference tape)))
 :hints (("Goal" :use (
   (:instance ts-lprob-initial-reference-heads-p-necc
     (head (mv-nth 0 (ts-lprob-entry-agrees-p-witness pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)
                    (ts-lscale-reference-after ell pos ram tape) tape))))
   (:instance ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller
     (head (mv-nth 0 (ts-lprob-entry-agrees-p-witness pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)
                    (ts-lscale-reference-after ell pos ram tape) tape))))
   (:instance ts-lmax-the-fitted-head-maximum-matches-the-executable-probability-state
     (head (mv-nth 0 (ts-lprob-entry-agrees-p-witness pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)
                    (ts-lscale-reference-after ell pos ram tape) tape))))
   (:instance ts-lscale-the-fitted-datapath-computes-the-executable-scaled-score-for-every-causal-position
     (head (mv-nth 0 (ts-lprob-entry-agrees-p-witness pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)
                    (ts-lscale-reference-after ell pos ram tape) tape)))
     (col (mv-nth 1 (ts-lprob-entry-agrees-p-witness pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)
                    (ts-lscale-reference-after ell pos ram tape) tape)))))
   :in-theory (union-theories '(ts-lprob-entry-agrees-p ts-latt-point-p ts-lprob-scale-span) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lprob-scaled-word-width
 (unsigned-byte-p 40 (ts-scw-scaled x))
 :hints (("Goal" :in-theory (enable ts-scw-scaled bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-lprob-max-fold-width
 (implies (posp n) (unsigned-byte-p 48 (ts-grid-max-fold n head prior)))
 :hints (("Goal" :expand ((ts-grid-max-fold n head prior))
    :in-theory (enable ts-hmax-word bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-lprob-binary-at-each-exponential-cell
 (let* ((end (ts-lprob-scale-span pos))
        (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p head col ell pos limit))
   (ts-probs-inputs head col out)))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-enter-scaling
     (:instance ts-lscale-grid-through (head 7) (col pos))
     (:instance ts-latt-index (h head) (j col))
     (:instance ts-lprob-max-fold-width (n (1+ pos)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
     (:instance ts-lprob-scaled-word-width
       (x (ts-ard-word :score (logapp 7 col head) (ts-mp-state-at (ts-awalk-span pos) pins prior))))
     (:instance ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum
       (probe (logapp 7 col head)) (hprobe head) (pins (nthcdr (ts-awalk-span pos) pins))
       (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
     ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller)
   :in-theory (union-theories '(ts-lprob-scale-span ts-latt-point-p ts-cell-coordinates-p ts-rwalk-domain
      ts-probs-inputs ts-hmax-inputs ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      unsigned-byte-p integer-range-p posp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-lprob-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
 (implies (ts-cell-coordinates-p head col ell pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) ell pos limit))))) :rule-classes nil))
(local (defthmd ts-lprob-bounds
 (implies (ts-cell-coordinates-p head col ell pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) ell pos limit))))
 :hints (("Goal" :use ((:instance ts-lprob-bounds-bits (h head) (c col) (p pos) (l ell) (e limit))) :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-lprob-enumerate (head col pos)
 (declare (xargs :measure (+ (* 128 (nfix head)) (nfix col)) :hints (("Goal" :in-theory (enable ts-aclr-first ts-aclr-prev-head ts-aclr-prev-col natp zp nfix)))))
 (if (and (natp head) (natp col) (natp pos) (< pos 128) (not (ts-aclr-first head col)))
   (1+ (ts-lprob-enumerate (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) pos)) 0)))
(local (defthmd ts-lprob-all-inputs
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p head col ell pos limit))
 (ts-probs-inputs-through head col pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)))
 :hints (("Goal" :induct (ts-lprob-enumerate head col pos) :in-theory (union-theories '((:induction ts-lprob-enumerate)) (theory 'minimal-theory)))
 ("Subgoal *1/1" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/2" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/3" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/4" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/5" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/6" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defun-sk ts-lprob-values-agree-p (ell pos prior ram tape)
 (forall (head col inner)
  (implies (ts-latt-point-p head col inner pos)
    (let ((v (ts-latt-model-cache t head col inner ell ram tape)))
      (and (signed-byte-p 16 v)
           (equal (ts-kbus-original t head col inner ell prior) (loghead 16 v))))))
 :rewrite :direct)

(local (defthmd ts-lprob-logical-scoring-leaves-the-reference-value-cache-unchanged
 (equal (ts-latt-model-cache t head col inner ell (ts-lscale-reference-after ell pos ram tape) tape)
        (ts-latt-model-cache t head col inner ell ram tape))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
      (acl2::addr (list :vc ell col (+ (* 8 (floor head 2)) inner)))
      (acl2::plan (take 3 (nthcdr 2 (acl2::tp-attend ell pos))))
      (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (e/d (ts-latt-model-cache ts-lscale-reference-after acl2::s14-plan-does-not-write-bank
         acl2::s14-body-does-not-write-bank acl2::tp-attend acl2::tp-block)
      (acl2::tp-read acl2::tp-run-plan floor acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))

(local (defthmd ts-lprob-ready-final-row
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p 7 pos ell pos limit))
 :hints (("Goal" :use (ts-lscale-domain)
   :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain (:e unsigned-byte-p) (:e <)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-from-probability-entry-to-the-original-value-entry
 (let* ((end (ts-lprob-layer-span pos))
        (out (ts-mp-state-at end pins prior))
        (logical (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape)
                (ts-latt-point-p head col 0 pos))
   (and (equal (ts-ard-word :prob (logapp 7 col head) out) (ts-lprob-logical head col logical tape))
        (equal (ts-ahead-word :sum 40 head out) (ts-lprob-denominator (1+ pos) head logical tape))
        (ts-resreg-state-p (ts-eprob-point 50 0 0 0 ell pos limit) (nth end pins) out)
        (equal (ts-kbus-original t h j i ell out) (ts-kbus-original t h j i ell prior))
        (implies (unsigned-byte-p 6 probe) (equal (ts-x-word probe out) (ts-x-word probe prior))))))
 :hints (("Goal" :use (ts-lprob-original-time ts-lprob-ready-final-row
    ts-lprob-the-scaling-clock-history-reaches-the-original-fitted-probability-loop
    ts-lprob-the-scaling-clock-history-establishes-the-reference-probability-inputs
    (:instance ts-lprob-all-inputs (head 7) (col pos))
    (:instance ts-lscale-the-exponential-entry-retains-the-original-value-cache-and-residual (head h) (col j) (inner i))
    (:instance ts-lprob-the-fitted-value-entry-has-the-executable-probability-and-its-positive-head-sum
      (pins (nthcdr (ts-lprob-scale-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-scale-span pos) pins prior))
      (ram (ts-lscale-reference-after ell pos ram tape)))
    (:instance ts-vtxp-the-probability-sweep-preserves-every-original-residual-word
      (pins (nthcdr (ts-lprob-scale-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)))
    (:instance ts-vtk-the-probability-sweep-retains-every-original-value-cache-word
      (pins (nthcdr (ts-lprob-scale-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)) (x i)))
   :in-theory (union-theories '(ts-lprob-layer-origin-p ts-lprob-layer-span ts-lprob-scale-span acl2::nth-of-nthcdr acl2::nfix-when-natp
      acl2::commutativity-of-+ ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e equal) (:e natp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lprob-validated-value-input
 (let* ((end (ts-lprob-layer-span pos)) (out (ts-mp-state-at end pins prior))
        (logical (ts-lscale-reference-after ell pos ram tape))
        (v (ts-latt-model-cache t head col inner ell logical tape)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape)
           (ts-lprob-values-agree-p ell pos prior ram tape) (ts-latt-point-p head col inner pos))
      (and (signed-byte-p 16 v)
           (equal (ts-kbus-original t head col inner ell out) (loghead 16 v))
           (equal (ts-ard-word :prob (logapp 7 col head) out) (ts-lprob-logical head col logical tape))
           (equal (ts-ahead-word :sum 40 head out) (ts-lprob-denominator (1+ pos) head logical tape)))))
 :hints (("Goal" :use (ts-lprob-values-agree-p-necc
      ts-lprob-logical-scoring-leaves-the-reference-value-cache-unchanged
      (:instance ts-lprob-from-probability-entry-to-the-original-value-entry (h head) (j col) (i inner) (probe 0)))
   :in-theory (union-theories '(ts-latt-point-p (:e unsigned-byte-p)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lprob-the-complete-score-and-probability-prefix-supplies-the-executable-value-inputs
 (let* ((end (ts-lprob-layer-span pos)) (out (ts-mp-state-at end pins prior))
        (logical (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape)
           (ts-lprob-values-agree-p ell pos prior ram tape))
    (ts-lvalue-entry-agrees-p ell pos out logical tape)))
 :hints (("Goal" :use (
      (:instance ts-lprob-validated-value-input
         (head (mv-nth 0 (ts-lvalue-entry-agrees-p-witness ell pos (ts-mp-state-at (ts-lprob-layer-span pos) pins prior)
                             (ts-lscale-reference-after ell pos ram tape) tape)))
         (col (mv-nth 1 (ts-lvalue-entry-agrees-p-witness ell pos (ts-mp-state-at (ts-lprob-layer-span pos) pins prior)
                             (ts-lscale-reference-after ell pos ram tape) tape)))
         (inner (mv-nth 2 (ts-lvalue-entry-agrees-p-witness ell pos (ts-mp-state-at (ts-lprob-layer-span pos) pins prior)
                             (ts-lscale-reference-after ell pos ram tape) tape)))))
   :in-theory (union-theories '(ts-lvalue-entry-agrees-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lprob-the-complete-score-and-probability-prefix-delivers-the-controller-and-preserves-the-residual
 (let ((end (ts-lprob-layer-span pos)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (ts-lprob-initial-reference-heads-p ram tape))
   (and (ts-resreg-state-p (ts-eprob-point 50 0 0 0 ell pos limit) (nth end pins) (ts-mp-state-at end pins prior))
        (implies (unsigned-byte-p 6 probe)
         (equal (ts-x-word probe (ts-mp-state-at end pins prior)) (ts-x-word probe prior))))))
 :hints (("Goal" :use (ts-lprob-original-time
    (:instance ts-lprob-from-probability-entry-to-the-original-value-entry (head 0) (col 0) (h 0) (j 0) (i 0)))
   :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
