; Derive all first-layer output-projection input lanes from the original
; tape, the trained probability calculation and the retained value words.
(in-package "SV")
(include-book "fitted-trained-attention-normalization-to-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vnt-entry-state (pos pins prior)
 (ts-mp-state-at (ts-pt-end pos) pins prior))
(defun ts-vnt-end (pos)
 (+ (ts-pt-end pos) (ts-vwalk-span pos) 8192))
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

(defun-sk ts-vnt-values-defined-p (pos st)
 (forall (head col inner)
  (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos)
                (unsigned-byte-p 3 inner))
   (unsigned-byte-p 16 (ts-kbus-original t head col inner 0 st))))
 :rewrite :direct)
(defun ts-vnt-coordinates-p (head col inner pos)
 (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 3 inner)
      (unsigned-byte-p 7 pos) (<= col pos)))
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

(defun ts-vnt-weighted-value (n head inner pos ram tape pins prior)
 (if (zp n) 0
  (let ((j (1- n)))
   (ts-vdot-signed-update (ts-vnt-weighted-value j head inner pos ram tape pins prior)
     (ts-pt-probability head j pos ram tape pins prior)
     (ts-kbus-original t head j inner 0 (ts-vnt-entry-state pos pins prior))))))
(local (defthmd ts-vnt-position-bound
 (implies (and (unsigned-byte-p 7 pos) (posp n) (<= n (1+ pos)))
  (and (unsigned-byte-p 7 (1- n)) (natp (1- n)) (<= (1- n) pos)))
 :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vnt-model-probabilities-are-the-actual-weighted-value-operands
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
      (unsigned-byte-p 3 head) (natp n) (<= n (1+ pos)))
  (equal (ts-vdot-fold n head inner 0 (ts-vnt-entry-state pos pins prior))
     (ts-vnt-weighted-value n head inner pos ram tape pins prior)))
 :hints (("Goal" :induct (ts-vnt-count n)
    :in-theory (union-theories '((:induction ts-vnt-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/1" :expand ((:free (st) (ts-vdot-fold n head inner 0 st))
      (ts-vnt-weighted-value n head inner pos ram tape pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-vnt-time-bounds ts-vnt-position-bound
     (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators (col (1- n))))
    :expand ((:free (st) (ts-vdot-fold n head inner 0 st))
         (ts-vnt-weighted-value n head inner pos ram tape pins prior))
    :in-theory (union-theories '(ts-vnt-entry-state natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defun ts-vnt-lane (column pos ram tape pins prior)
 (let* ((head (logtail 3 column)) (inner (loghead 3 column))
        (raw (ts-vnt-weighted-value (1+ pos) head inner pos ram tape pins prior))
        (den (ts-pt-denominator (1+ pos) head pos ram tape pins prior)))
  (loghead 16 (s14-div-result-word (loghead 64 (logext 56 raw)) den))))
(local (defthmd ts-vnt-normalization-geometry
 (implies (and (natp (ts-pt-end pos)) (natp (ts-vwalk-span pos)) (unsigned-byte-p 7 pos)
          (unsigned-byte-p 6 column))
   (and (natp (+ (ts-vwalk-span pos) 8192)) (natp (1+ pos))
        (unsigned-byte-p 3 (logtail 3 column))
        (equal (+ (ts-pt-end pos) (+ (ts-vwalk-span pos) 8192)) (ts-vnt-end pos))
        (equal (+ (+ (ts-vwalk-span pos) 8192) (ts-pt-end pos)) (ts-vnt-end pos))))
 :hints (("Goal" :in-theory (e/d (ts-vnt-end natp unsigned-byte-p integer-range-p bitops::unsigned-byte-p-of-logtail)
       (ts-pt-end ts-vwalk-span))))))
(defthmd ts-vnt-the-original-first-layer-tape-and-cached-values-determine-every-output-projection-lane
 (let* ((end (ts-vnt-end pos)) (st (ts-mp-state-at end pins prior))
        (lane (ts-ac-source-word nil column st)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
       (ts-vnt-values-defined-p pos (ts-vnt-entry-state pos pins prior)) (unsigned-byte-p 6 column)
       (ts-nc-live-window-p end pins prior))
   (and (unsigned-byte-p 16 lane) (equal lane (ts-vnt-lane column pos ram tape pins prior))
     (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 0 pos limit) (nth end pins) st))))
 :hints (("Goal" :use (ts-vnt-time-bounds ts-vnt-entry ts-vnt-normalization-geometry
   (:instance ts-vnt-all-eight-heads-are-positive (n 8))
   (:instance ts-vnt-all-value-products-defined (head 7) (col pos) (inner 7))
   (:instance ts-vnt-head-sum (head (logtail 3 column)))
   (:instance ts-vnt-model-probabilities-are-the-actual-weighted-value-operands
     (head (logtail 3 column)) (inner (loghead 3 column)) (n (1+ pos)))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-pt-end pos)) (n (+ (ts-vwalk-span pos) 8192)))
   (:instance ts-vnp-all-64-normalized-attention-lanes-reach-the-output-projection-input
     (ell 0) (pins (nthcdr (ts-pt-end pos) pins)) (prior (ts-vnt-entry-state pos pins prior))))
  :in-theory (union-theories '(ts-vnt-lane ts-vnt-entry-state ts-vnt-coordinates-p
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr acl2::nfix-when-natp
      (:e unsigned-byte-p) (:e nfix) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
