; Compose the first token's tape intake, attention, and complete layer.
(in-package "SV")
(include-book "fitted-trained-attention-residual-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-vtc-gt-times
 (implies (ts-gt-origin pos limit pins prior tape)
 (and (ts-rwalk-domain 0 pos limit) (natp (ts-gt-start pos)) (natp (ts-scale-span pos)) (natp (ts-gt-end pos)) (<= (ts-gt-start pos) (ts-gt-end pos))))
 :hints (("Goal" :in-theory (e/d (ts-gt-origin ts-gt-start ts-gt-end ts-kwalk-tape-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span natp unsigned-byte-p integer-range-p)
  (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-vtc-gt-plus-zero (implies (natp n) (and (equal (+ 0 n) n) (equal (+ n 0) n))) :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vtc-gt-loop
 (let ((k (ts-gt-start pos)))
 (implies (ts-gt-origin pos limit pins prior tape)
 (and (ts-cell-loop-p 0 pos limit (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-nc-live-window-p k pins prior))))
 :hints (("Goal" :use (ts-vtc-gt-times
  (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (ts-gt-start pos)) (n (ts-gt-end pos)))
  (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-gt-start pos)) (n (ts-scale-span pos)))
  ts-awalk-the-original-tape-reaches-score-scaling-at-its-exact-clock)
  :in-theory (union-theories '(ts-gt-origin ts-gt-start ts-gt-end ts-cell-loop-p ts-scale-point ts-awalk-point
    ts-vtc-gt-plus-zero acl2::nth-of-nthcdr acl2::nfix-when-natp (:e nfix) (:e binary-+) (:e natp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtc-pt-times
 (implies (ts-pt-origin pos limit pins prior tape)
   (and (ts-rwalk-domain 0 pos limit) (natp (ts-gt-end pos)) (natp (ts-probs-span pos))
        (natp (ts-pt-end pos)) (<= (ts-gt-end pos) (ts-pt-end pos)) (unsigned-byte-p 7 pos)))
 :hints (("Goal" :in-theory (e/d (ts-pt-origin ts-pt-end ts-gt-end ts-gt-start ts-kwalk-tape-entry-p ts-awalk-span
    ts-scale-span ts-probs-span ts-rwalk-domain natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-vtc-pt-plus-zero
 (implies (natp k) (and (equal (+ 0 k) k) (equal (+ k 0) k)))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vtc-pt-loop-entry
 (let ((k (ts-gt-end pos)))
  (implies (ts-pt-origin pos limit pins prior tape)
    (and (ts-gt-origin pos limit pins prior tape)
       (ts-probs-loop-p 0 pos limit (nthcdr k pins) (ts-mp-state-at k pins prior)))))
 :hints (("Goal" :use (ts-vtc-pt-times ts-scale-the-original-trained-tape-reaches-the-exponential-loop
  (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (ts-gt-end pos)) (n (ts-pt-end pos)))
  (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-gt-end pos)) (n (ts-probs-span pos))))
 :in-theory (union-theories '(ts-pt-origin ts-gt-origin ts-probs-loop-p ts-gt-end ts-gt-start ts-pt-end ts-scale-point ts-eprob-point ts-vtc-pt-plus-zero
   acl2::nth-of-nthcdr acl2::nfix-when-natp (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-vtc-pt-row-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)))
 (and (unsigned-byte-p 10 (logapp 7 col head)) (unsigned-byte-p 4 head)
   (equal (loghead 7 (logapp 7 col head)) col) (equal (logtail 7 (logapp 7 col head)) head))) :rule-classes nil))
(local (defthmd ts-vtc-pt-row
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col))
  (and (unsigned-byte-p 10 (logapp 7 col head)) (unsigned-byte-p 4 head)
   (equal (loghead 7 (logapp 7 col head)) col) (equal (logtail 7 (logapp 7 col head)) head)))
 :hints (("Goal" :use ((:instance ts-vtc-pt-row-bits (h head) (c col))) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-vtc-pt-scaled-width
 (unsigned-byte-p 40 (ts-scw-scaled v))
 :hints (("Goal" :in-theory (enable ts-scw-scaled bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-vtc-pt-mask48 (unsigned-byte-p 48 (loghead 48 v))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-vtc-pt-maximum-width
 (unsigned-byte-p 48 (ts-gt-max-fold n head pos ram tape pins prior))
 :hints (("Goal" :expand ((ts-gt-max-fold n head pos ram tape pins prior))
   :in-theory (union-theories '(ts-hmax-word ts-vtc-pt-mask48 (:e ts-ahinit-value) (:e unsigned-byte-p)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtc-pt-original-inputs
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-cell-coordinates-p head col 0 pos limit)
       (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
   (ts-probs-inputs head col (ts-mp-state-at (ts-gt-end pos) pins prior)))
 :hints (("Goal" :use (ts-vtc-pt-loop-entry ts-vtc-pt-row
    (:instance ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop (probe (logapp 7 col head)) (ram nil))
    (:instance ts-vtc-pt-scaled-width (v (ts-atape-fold 8 head col pos nil tape pins prior)))
    (:instance ts-vtc-pt-maximum-width (n (1+ pos)) (ram nil)))
 :in-theory (union-theories '(ts-cell-coordinates-p ts-probs-inputs ts-hmax-inputs (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-vtc-pt-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (limit (loghead 7 e)))
 (implies (ts-cell-coordinates-p head col 0 pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) 0 pos limit))))) :rule-classes nil))
(local (defthmd ts-vtc-pt-bounds
 (implies (ts-cell-coordinates-p head col 0 pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) 0 pos limit))))
 :hints (("Goal" :use ((:instance ts-vtc-pt-bounds-bits (h head) (c col) (p pos) (e limit))) :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-vtc-pt-enumerate (head col pos)
 (declare (xargs :measure (+ (* 128 (nfix head)) (nfix col)) :hints (("Goal" :in-theory (enable ts-aclr-first ts-aclr-prev-head ts-aclr-prev-col natp zp nfix)))))
 (if (and (natp head) (natp col) (natp pos) (< pos 128) (not (ts-aclr-first head col)))
   (1+ (ts-vtc-pt-enumerate (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) pos)) 0)))
(local (defthmd ts-vtc-pt-all-inputs
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-cell-coordinates-p head col 0 pos limit) (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
 (ts-probs-inputs-through head col pos (ts-mp-state-at (ts-gt-end pos) pins prior)))
 :hints (("Goal" :induct (ts-vtc-pt-enumerate head col pos) :in-theory (union-theories '((:induction ts-vtc-pt-enumerate)) (theory 'minimal-theory)))
 ("Subgoal *1/1" :use (ts-vtc-pt-bounds ts-vtc-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/2" :use (ts-vtc-pt-bounds ts-vtc-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/3" :use (ts-vtc-pt-bounds ts-vtc-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/4" :use (ts-vtc-pt-bounds ts-vtc-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/5" :use (ts-vtc-pt-bounds ts-vtc-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/6" :use (ts-vtc-pt-bounds ts-vtc-pt-original-inputs) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtc-score-time-arithmetic
 (implies (ts-rwalk-domain 0 pos limit)
  (and (natp (ts-awalk-span pos)) (natp (ts-gt-start pos))
       (<= 109976 (ts-gt-start pos))))
 :hints (("Goal" :in-theory (enable ts-rwalk-domain ts-gt-start ts-awalk-span natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vtc-score-entry
 (implies (ts-gt-origin pos limit pins prior tape)
   (ts-aslot-entry-p 0 pos limit (nthcdr 109976 pins) (ts-mp-state-at 109976 pins prior)))
 :hints (("Goal" :use (ts-vtc-gt-times ts-vtc-score-time-arithmetic
    (:instance ts-kwalk-the-original-tape-fills-the-first-layer-cache-and-reaches-attention-after-109976-clocks
        (v t) (b 0) (p 0) (ram nil) (probe 0))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-gt-end pos)) (i (ts-gt-start pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109976) (n (ts-awalk-span pos))))
  :in-theory (union-theories '(ts-aslot-entry-p ts-gt-origin ts-gt-start ts-rwalk-point
    ts-kwalk-coordinate ts-awalk-point acl2::nth-of-nthcdr acl2::nfix-when-natp
    (:e nfix) (:e ts-kwalk-site) (:e ts-kwalk-age) (:e ts-kwalk-row) (:e binary-+) (:e natp)
    (:e booleanp) (:e bitp) (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtc-scaling-entry
 (let ((k (ts-gt-start pos)))
  (implies (ts-gt-origin pos limit pins prior tape)
   (ts-vtk-scale-entry-p 0 pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use (ts-vtc-gt-loop)
   :in-theory (union-theories '(ts-vtk-scale-entry-p ts-cell-loop-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtc-no-earlier-values-at-first-position
 (ts-vtc-earlier-values-defined-p 0 prior)
 :hints (("Goal" :in-theory (union-theories '(ts-vtc-earlier-values-defined-p unsigned-byte-p integer-range-p
       (:e expt)) (theory 'minimal-theory))))))

(local (defthmd ts-vtf-no-prior-key
 (ts-atape-prior-keys-p 7 0 7 0 pins prior)
 :hints (("Goal" :expand ((:free (h i) (ts-atape-prior-keys-p h 0 i 0 pins prior)))
  :in-theory (union-theories '(ts-atape-prior-keys-p ts-atape-prior-key-p (:e ts-adot-bounded)
      (:e ts-adot-first) (:e ts-adot-h) (:e ts-adot-j) (:e ts-adot-i) (:e equal)) (theory 'minimal-theory))
  :do-not-induct t))))

(local (defthmd ts-vnt-time-bounds
 (implies (ts-pt-origin pos limit pins prior tape)
  (and (ts-rwalk-domain 0 pos limit) (unsigned-byte-p 7 pos)
       (natp (ts-pt-end pos)) (natp (ts-vwalk-span pos))
       (<= (+ (ts-pt-end pos) (ts-vwalk-span pos)) (ts-vnt-end pos))))
 :hints (("Goal" :in-theory (e/d (ts-pt-origin ts-vnt-end ts-kwalk-tape-entry-p ts-pt-end ts-gt-end ts-gt-start
    ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span ts-rwalk-domain natp unsigned-byte-p integer-range-p)
    (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-vnt-first-pin-of-the-suffix
 (implies (natp k) (equal (nth 0 (nthcdr k pins)) (nth k pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-vnt-combined-time-is-natural
 (implies (and (natp (ts-pt-end pos)) (natp (ts-vwalk-span pos))) (natp (ts-vnt-end pos)))
 :hints (("Goal" :in-theory (e/d (ts-vnt-end natp) (ts-pt-end ts-vwalk-span))))))

(local (defthmd ts-vnt-value-boundary-is-natural
 (implies (and (natp (ts-pt-end pos)) (natp (ts-vwalk-span pos)))
  (natp (+ (ts-pt-end pos) (ts-vwalk-span pos))))
 :hints (("Goal" :in-theory (e/d (natp) (ts-pt-end ts-vwalk-span))))))

(local (defthmd ts-vnt-entry
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
              (ts-nc-live-window-p (ts-vnt-end pos) pins prior))
   (ts-vframe-entry-p 0 pos limit (nthcdr (ts-pt-end pos) pins) (ts-vnt-entry-state pos pins prior)))
 :hints (("Goal" :use (ts-vnt-time-bounds ts-vnt-combined-time-is-natural ts-vnt-value-boundary-is-natural
    (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
      (head 0) (col 0) (ram nil))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n (ts-vnt-end pos)) (i (+ (ts-pt-end pos) (ts-vwalk-span pos))))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-pt-end pos)) (n (ts-vwalk-span pos))))
   :in-theory (union-theories '(ts-vnt-entry-state ts-vframe-entry-p ts-eprob-point ts-vwalk-point
     ts-rwalk-domain unsigned-byte-p integer-range-p (:e expt) ts-vnt-first-pin-of-the-suffix
     (:e nfix) (:e natp) (:e <) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vnt-head-sum
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
               (unsigned-byte-p 3 head))
  (and (ts-vns-head-ready-p head (ts-vnt-entry-state pos pins prior))
       (equal (ts-ahead-word :sum 40 head (ts-vnt-entry-state pos pins prior))
              (ts-pt-denominator (1+ pos) head pos ram tape pins prior))))
 :hints (("Goal" :use (ts-vnt-time-bounds
    (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators (col 0)))
   :in-theory (union-theories '(ts-vnt-entry-state ts-vns-head-ready-p posp
     acl2::unsigned-byte-p-forward (:e unsigned-byte-p) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vnt-count (n) (if (zp n) 0 (1+ (ts-vnt-count (1- n))))))
(local (defthmd ts-vnt-all-eight-heads-are-positive
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
               (natp n) (<= n 8))
  (ts-vns-heads-ready-p n (ts-vnt-entry-state pos pins prior)))
 :hints (("Goal" :induct (ts-vnt-count n)
     :in-theory (union-theories '((:induction ts-vnt-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-vnt-head-sum (head (1- n)) (ram nil)))
    :expand ((ts-vns-heads-ready-p n (ts-vnt-entry-state pos pins prior)))
    :in-theory (union-theories '(unsigned-byte-p integer-range-p natp zp (:e expt)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-vns-heads-ready-p 0 (ts-vnt-entry-state pos pins prior)))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm ts-vnt-coordinate-step-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)) (i (loghead 3 i)) (pos (loghead 7 pos)))
  (implies (ts-vnt-coordinates-p h j i pos)
    (and (ts-adot-bounded h j i pos)
       (implies (not (ts-adot-first h j i))
         (ts-vnt-coordinates-p (ts-adot-h h j i) (ts-adot-j j i pos) (ts-adot-i i) pos)))))
 :rule-classes nil))
(local (defthmd ts-vnt-coordinate-step
 (implies (ts-vnt-coordinates-p head col inner pos)
    (and (ts-adot-bounded head col inner pos)
       (implies (not (ts-adot-first head col inner))
          (ts-vnt-coordinates-p (ts-adot-h head col inner) (ts-adot-j col inner pos) (ts-adot-i inner) pos))))
 :hints (("Goal" :use ((:instance ts-vnt-coordinate-step-bits (h head) (j col) (i inner)))
    :in-theory (union-theories '(ts-vnt-coordinates-p acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-vnt-single-pair-defined
 (let ((entry (ts-vnt-entry-state pos pins prior)))
  (implies (and (ts-vnt-coordinates-p head col inner pos)
        (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
        (ts-vnt-values-defined-p pos entry))
  (ts-vdot-input-p head col inner 0 entry)))
 :hints (("Goal" :use (
   (:instance ts-vnt-values-defined-p-necc (st (ts-vnt-entry-state pos pins prior)))
   (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators)
   (:instance bitops::unsigned-byte-p-incr (acl2::a 31) (acl2::b 32) (acl2::x (ts-pt-probability head col pos ram tape pins prior))))
  :in-theory (union-theories '(ts-vnt-entry-state ts-vnt-coordinates-p ts-vdot-input-p (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vnt-all-value-products-defined
 (let ((entry (ts-vnt-entry-state pos pins prior)))
  (implies (and (ts-vnt-coordinates-p head col inner pos)
          (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
          (ts-vnt-values-defined-p pos entry))
    (ts-vdot-inputs-through head col inner 0 pos entry)))
 :hints (("Goal" :induct (ts-vdot-inputs-through head col inner 0 pos (ts-vnt-entry-state pos pins prior))
   :in-theory (union-theories '((:induction ts-vdot-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :use (ts-vnt-coordinate-step ts-vnt-single-pair-defined)
   :expand ((ts-vdot-inputs-through head col inner 0 pos (ts-vnt-entry-state pos pins prior)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-vnt-coordinate-step ts-vnt-single-pair-defined)
   :expand ((ts-vdot-inputs-through head col inner 0 pos (ts-vnt-entry-state pos pins prior)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :use (ts-vnt-coordinate-step ts-vnt-single-pair-defined)
   :expand ((ts-vdot-inputs-through head col inner 0 pos (ts-vnt-entry-state pos pins prior)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/4" :use (ts-vnt-coordinate-step ts-vnt-single-pair-defined)
   :expand ((ts-vdot-inputs-through head col inner 0 pos (ts-vnt-entry-state pos pins prior)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-vns-count (n) (if (zp n) 0 (1+ (ts-vns-count (1- n))))))

(local (defthmd ts-vns-selected-head-ready
 (implies (and (natp h) (natp n) (< h n) (ts-vns-heads-ready-p n prior))
  (ts-vns-head-ready-p h prior))
 :hints (("Goal" :induct (ts-vns-count n)
     :in-theory (union-theories '((:induction ts-vns-count) ts-vns-heads-ready-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal h (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-head-and-time-bounds
 (implies (and (ts-rwalk-domain ell pos limit) (natp row) (< row 64))
   (and (natp (ts-vwalk-span pos)) (unsigned-byte-p 9 row) (unsigned-byte-p 4 (logtail 3 row))
        (natp (logtail 3 row)) (< (logtail 3 row) 8)))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 3) (acl2::size 3) (acl2::i row)))
    :in-theory (e/d (ts-vwalk-span ts-rwalk-domain natp unsigned-byte-p integer-range-p
               bitops::logtail-natp) (bitops::unsigned-byte-p-of-logtail))))))
(local (defthmd ts-vns-fold-fits-the-weighted-value-word
 (unsigned-byte-p 56 (ts-vdot-fold n head component ell prior))
 :hints (("Goal" :expand ((ts-vdot-fold n head component ell prior))
   :in-theory (union-theories '(ts-vdot-signed-update bitops::unsigned-byte-p-of-loghead
          (:e unsigned-byte-p) (:e nfix) (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-value-numerator-and-head-sum
 (let ((at (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
       (natp row) (< row 64))
   (and (equal (ts-ard-word :att row at)
       (ts-vdot-fold (1+ pos) (logtail 3 row) (loghead 3 row) ell prior))
        (equal (ts-ahead-word :sum 40 (logtail 3 row) at)
               (ts-ahead-word :sum 40 (logtail 3 row) prior)))))
 :hints (("Goal" :use (ts-vns-head-and-time-bounds
     (:instance ts-vdot-at-normalization-entry-every-weighted-value-fold-matches-the-fitted-attention-ram (probe row))
     (:instance ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
       (n (ts-vwalk-span pos)) (probe 0) (head (logtail 3 row)) (v t)))
  :in-theory (union-theories '(ts-vframe-entry-p (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-value-produced-binary-weighted-words-and-positive-head-sums
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
       (ts-vns-heads-ready-p 8 prior) (natp row) (< row 64))
    (ts-vns-input-p row (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
 :hints (("Goal" :use (ts-vns-value-numerator-and-head-sum ts-vns-head-and-time-bounds
       (:instance ts-vns-selected-head-ready (n 8) (h (logtail 3 row)))
       (:instance ts-vns-fold-fits-the-weighted-value-word (n (1+ pos)) (head (logtail 3 row)) (component (loghead 3 row))))
  :in-theory (union-theories '(ts-vns-input-p ts-vns-head-ready-p ts-vframe-entry-p (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-all-value-produced-numerators-and-denominators
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
       (ts-vns-heads-ready-p 8 prior) (natp n) (<= n 64))
   (ts-vns-inputs-p n 0 (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
 :hints (("Goal" :induct (ts-vns-count n)
      :in-theory (union-theories '((:induction ts-vns-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vns-value-produced-binary-weighted-words-and-positive-head-sums (row (1- n))))
   :expand ((ts-vns-inputs-p n 0 (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
   :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vns-inputs-p n 0 (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
   :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vns-span-natural
 (implies (ts-rwalk-domain ell pos limit) (natp (ts-vwalk-span pos)))
 :hints (("Goal" :in-theory (enable ts-rwalk-domain ts-vwalk-span natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vns-first-pin-of-the-suffix
 (implies (natp k) (equal (nth 0 (nthcdr k pins)) (nth k pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-vns-value-entry
 (let* ((start (ts-vwalk-span pos)) (at (ts-mp-state-at start pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
       (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior))
    (ts-vns-entry-p 0 ell pos limit (nthcdr start pins) at)))
 :hints (("Goal" :use ((:instance ts-vns-all-value-produced-numerators-and-denominators (n 64))
       (:instance ts-vwalk-all-value-sums-reach-normalization-after-the-exact-scheduled-clocks)
       ts-vns-span-natural)
   :in-theory (union-theories '(ts-vns-entry-p ts-vframe-entry-p ts-vnc-coordinate ts-vwalk-point
        ts-vns-first-pin-of-the-suffix
        (:e natp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtr-attention-blocks-are-layer-blocks-15-through-23
 (equal (take 24 (acl2::tp-layer 0 0))
        (append (take 15 (acl2::tp-layer 0 0)) (acl2::tp-attend 0 0)))
 :hints (("Goal" :in-theory (enable acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-block)))))

(local (defthmd ts-vtr-reference-cut
 (equal (ts-fj-layer-state 24 0 0 ram tape)
        (acl2::tp-run-plan (acl2::tp-attend 0 0) (ts-fj-layer-state 15 0 0 ram tape)
             (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use (ts-vtr-attention-blocks-are-layer-blocks-15-through-23
    (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
     (acl2::p (take 15 (acl2::tp-layer 0 0))) (acl2::q (acl2::tp-attend 0 0))
     (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-fj-layer-state acl2::s14-m1-layer-state) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtx-first-reference-no-x-write-in-attention
 (acl2::s14-plan-does-not-write-bank (acl2::tp-attend 0 0) :x)
 :hints (("Goal" :in-theory (enable acl2::tp-attend acl2::tp-block acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank)))))
(local (defthmd ts-vtx-first-reference-x-preserved
 (equal (ts-rmodel-read :x probe (ts-fj-layer-state 24 0 0 layer tape) tape)
        (ts-rmodel-read :x probe (ts-fj-layer-state 13 0 0 layer tape) tape))
 :hints (("Goal" :use (
    (:instance ts-vtr-reference-cut (ram layer))
    (:instance ts-rbind-the-two-reference-rotations-preserve-the-value-and-activation-arrays
      (bank :x) (ell 0) (pos 0) (i probe) (ram layer))
    (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
      (acl2::addr (list :x probe)) (acl2::plan (acl2::tp-attend 0 0))
      (acl2::ram (ts-fj-layer-state 15 0 0 layer tape))
      (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-rmodel-read ts-vtx-first-reference-no-x-write-in-attention (:e member-equal)
     (:e car) (:e cdr) (:e consp) (:e equal) acl2::car-cons acl2::cdr-cons) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-projection-prefix
 (let ((out (ts-mp-state-at 94872 pins prior))
       (model (ts-fj-layer-state 13 0 0 (ts-qjoin-embedded 0 ram tape) tape)))
  (implies (ts-pt-origin 0 limit pins prior tape)
   (and (ts-ref-x-ram-agrees-p out model tape)
        (ts-resreg-state-p (list 1 0 22 0 0 0 0 0 0 limit) (nth 94872 pins) out)
        (ts-nc-live-window-p 109464 pins prior) (ts-nc-live-window-p 109976 pins prior)
        (ts-rwalk-domain 0 0 limit))))
 :hints (("Goal" :use (
    (:instance ts-qjoin-the-94872-clocks-from-tape-intake-to-rotary-entry-establish-all-three-trained-projections
        (pos 0) (bank :q) (probe 0))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109976) (i 94872))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109976) (i 109464)))
   :in-theory (union-theories '(ts-pt-origin ts-kwalk-tape-entry-p ts-rwalk-domain
      (:e ts-qjoin-rows) (:e unsigned-byte-p) (:e natp) (:e member-equal) (:e <) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-rotation-entry
 (implies (ts-pt-origin 0 limit pins prior tape)
  (ts-rkeep-rotation-p 0 0 limit (nthcdr 94872 pins) (ts-mp-state-at 94872 pins prior)))
 :hints (("Goal" :use ((:instance ts-vtx-first-projection-prefix (ram nil))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 94872) (n 14592)))
  :in-theory (union-theories '(ts-rkeep-rotation-p ts-rwalk-coordinate ts-rwalk-point
     acl2::nth-of-nthcdr (:e natp) (:e nfix) (:e binary-+) (:e ts-rwalk-site) (:e ts-rwalk-row) (:e ts-rwalk-age))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-cache-entry
 (implies (ts-pt-origin 0 limit pins prior tape)
  (ts-kwalk-entry-p 0 0 limit (nthcdr 109464 pins) (ts-mp-state-at 109464 pins prior)))
 :hints (("Goal" :use ((:instance ts-vtx-first-projection-prefix (ram nil))
       (:instance ts-rbind-the-first-109464-clocks-deliver-the-original-values-and-reach-the-cache-copy
          (pos 0) (probe 0) (ram nil))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109464) (n 512)))
  :in-theory (union-theories '(ts-pt-origin ts-kwalk-tape-entry-p ts-rbind-tape-entry-p ts-kwalk-entry-p ts-kwalk-coordinate ts-rwalk-point
     acl2::nth-of-nthcdr (:e natp) (:e nfix) (:e binary-+) (:e ts-kwalk-site) (:e ts-kwalk-row) (:e ts-kwalk-age) (:e unsigned-byte-p))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-cache-and-rotation-preserve-the-residual
 (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at 109976 pins prior)) (ts-x-word probe (ts-mp-state-at 94872 pins prior))))
 :hints (("Goal" :use (ts-vtx-first-rotation-entry ts-vtx-first-cache-entry
   (:instance ts-rspan-all-value-and-activation-cells-survive-the-complete-rotation (ell 0) (pos 0)
      (pins (nthcdr 94872 pins)) (prior (ts-mp-state-at 94872 pins prior)))
   (:instance ts-vtx-the-512-cache-copy-clocks-hold-every-residual-word (ell 0) (pos 0)
      (pins (nthcdr 109464 pins)) (prior (ts-mp-state-at 109464 pins prior))))
  :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtx-first-score-and-probability-preserve-the-residual
 (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at 112024 pins prior)) (ts-x-word probe (ts-mp-state-at 109976 pins prior))))
 :hints (("Goal" :use (ts-vtf-no-prior-key
    (:instance ts-vtc-pt-loop-entry (pos 0))
    (:instance ts-vtc-score-entry (pos 0))
    (:instance ts-vtc-scaling-entry (pos 0))
    (:instance ts-vtc-pt-all-inputs (head 7) (col 0) (pos 0))
    (:instance ts-vtx-the-full-score-traversal-holds-every-residual-word (ell 0) (pos 0)
       (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior)))
    (:instance ts-vtx-score-scaling-and-head-maximum-clocks-hold-every-residual-word (ell 0) (pos 0)
       (pins (nthcdr 110680 pins)) (prior (ts-mp-state-at 110680 pins prior)))
    (:instance ts-vtxp-the-probability-sweep-preserves-every-original-residual-word (ell 0) (pos 0)
       (pins (nthcdr 111832 pins)) (prior (ts-mp-state-at 111832 pins prior))))
  :in-theory (union-theories '(ts-cell-coordinates-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     ts-probs-loop-p ts-rwalk-domain (:e ts-gt-start) (:e ts-gt-end) (:e ts-awalk-span) (:e ts-scale-span) (:e ts-probs-span)
     (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-value-conditions
 (let ((st (ts-vnt-entry-state 0 pins prior)) (tail (nthcdr 112024 pins)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p (ts-vnt-end 0) pins prior))
   (and (ts-vframe-entry-p 0 0 limit tail st)
        (ts-vdot-inputs-through 7 0 7 0 0 st) (ts-vns-heads-ready-p 8 st))))
 :hints (("Goal" :use (ts-vtf-no-prior-key
     (:instance ts-vtc-no-earlier-values-at-first-position (prior (ts-mp-state-at 109464 pins prior)))
     (:instance ts-vtc-the-original-cache-copy-and-earlier-causal-values-establish-the-complete-value-input-vector (pos 0))
     (:instance ts-vnt-entry (pos 0))
     (:instance ts-vnt-all-eight-heads-are-positive (pos 0) (n 8))
     (:instance ts-vnt-all-value-products-defined (head 7) (col 0) (inner 7) (pos 0)))
  :in-theory (union-theories '(ts-vnt-coordinates-p (:e ts-pt-end) (:e unsigned-byte-p) (:e <) (:e natp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-normalization-entry
 (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p (ts-vnt-end 0) pins prior))
   (ts-vns-entry-p 0 0 0 limit (nthcdr 113048 pins) (ts-mp-state-at 113048 pins prior)))
 :hints (("Goal" :use (ts-vtx-first-value-conditions
    (:instance ts-vns-value-entry (ell 0) (pos 0) (pins (nthcdr 112024 pins)) (prior (ts-vnt-entry-state 0 pins prior))))
  :in-theory (union-theories '(ts-vnt-entry-state ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       acl2::nthcdr-of-nthcdr (:e ts-vwalk-span) (:e ts-pt-end) (:e unsigned-byte-p) (:e natp) (:e nfix) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-first-value-and-normalization-preserve-the-residual
 (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p (ts-vnt-end 0) pins prior)
               (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at (ts-vnt-end 0) pins prior)) (ts-x-word probe (ts-mp-state-at 112024 pins prior))))
 :hints (("Goal" :use (ts-vtx-first-value-conditions ts-vtx-first-normalization-entry
       (:instance ts-vtx-value-clear-and-accumulation-clocks-hold-every-residual-word (ell 0) (pos 0)
         (pins (nthcdr 112024 pins)) (prior (ts-mp-state-at 112024 pins prior)))
       (:instance ts-vtxn-all-attention-normalization-rows-hold-every-original-residual-word
         (n 64) (row 0) (ell 0) (pos 0) (pins (nthcdr 113048 pins)) (prior (ts-mp-state-at 113048 pins prior)))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 113048) (n 8192)))
  :in-theory (union-theories '(ts-vnt-entry-state ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (:e ts-vnt-end) (:e ts-vwalk-span) (:e ts-pt-end) (:e natp) (:e binary-*) (:e binary-+) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-vtx-the-first-token-arrives-at-the-output-projection-with-its-reference-residual
 (let* ((out (ts-mp-state-at (ts-vnt-end 0) pins prior))
        (layer (ts-qjoin-embedded 0 ram tape))
        (before (ts-fj-layer-state 24 0 0 layer tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p (ts-vnt-end 0) pins prior))
    (ts-ref-x-ram-agrees-p out before tape)))
 :hints (("Goal" :use (ts-vtx-first-projection-prefix
    (:instance ts-vtx-first-cache-and-rotation-preserve-the-residual
      (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-vnt-end 0) pins prior)
                  (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape)))
    (:instance ts-vtx-first-score-and-probability-preserve-the-residual
      (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-vnt-end 0) pins prior)
                  (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape)))
    (:instance ts-vtx-first-value-and-normalization-preserve-the-residual
      (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-vnt-end 0) pins prior)
                  (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape)))
    (:instance ts-vtx-first-reference-x-preserved (layer (ts-qjoin-embedded 0 ram tape))
      (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-vnt-end 0) pins prior)
                  (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape)))
    (:instance ts-ref-x-ram-agrees-p-necc
      (prior (ts-mp-state-at 94872 pins prior)) (ram (ts-fj-layer-state 13 0 0 (ts-qjoin-embedded 0 ram tape) tape))
      (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-vnt-end 0) pins prior)
                  (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape))))
   :in-theory (union-theories '(ts-ref-x-ram-agrees-p ts-rmodel-read) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-vtx-the-first-token-completes-the-entire-first-trained-layer-from-its-original-tape
 (let* ((end (ts-vtr-first-layer-end))
        (out (ts-mp-state-at end pins prior))
        (after (acl2::tp-run-plan (acl2::tp-layer 0 0) (ts-qjoin-embedded 0 ram tape)
                   (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p end pins prior))
   (and (ts-ref-x-ram-agrees-p out after tape)
        (ts-pv-output-agrees-p out after tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 0 0 limit) (nth end pins) out))))
 :hints (("Goal" :use (ts-vtx-the-first-token-arrives-at-the-output-projection-with-its-reference-residual
      ts-vtr-the-first-trained-layer-completes-from-the-tape-and-its-reference-residual-at-attention-exit
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (ts-vtr-first-layer-end)) (i (ts-vnt-end 0))))
    :in-theory (union-theories '((:e ts-vtr-first-layer-end) (:e ts-vnt-end) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
