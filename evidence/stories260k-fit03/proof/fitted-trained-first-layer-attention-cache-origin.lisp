; Derive the fitted value-cache inputs from the original first-layer
; cache copy, and remove the cache premises at token position zero.
(in-package "SV")
(include-book "fitted-trained-attention-value-cache-preservation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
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
(local (defthmd ts-vtc-first-layer-probability-sweep-keeps-the-value-cache
 (implies (and (ts-pt-origin pos limit pins prior tape)
               (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
   (equal (ts-kbus-original t head col inner 0 (ts-vnt-entry-state pos pins prior))
          (ts-kbus-original t head col inner 0 (ts-mp-state-at (ts-gt-end pos) pins prior))))
 :hints (("Goal" :use (ts-vtc-pt-times ts-vtc-pt-loop-entry
       (:instance ts-vtc-pt-all-inputs (head 7) (col pos))
       (:instance ts-vtk-the-probability-sweep-retains-every-original-value-cache-word
         (ell 0) (h head) (j col) (x inner) (pins (nthcdr (ts-gt-end pos) pins))
         (prior (ts-mp-state-at (ts-gt-end pos) pins prior))))
  :in-theory (union-theories '(ts-vnt-entry-state ts-pt-end ts-cell-coordinates-p ts-rwalk-domain
          ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e unsigned-byte-p) (:e natp) (:e equal))
       (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtc-the-first-layer-value-cache-at-accumulation-matches-its-original-trained-or-retained-word
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
               (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 3 inner))
   (equal (ts-kbus-original t head col inner 0 (ts-vnt-entry-state pos pins prior))
          (ts-kpage-reference t head col inner pos ram tape pins prior)))
 :hints (("Goal" :use (ts-vtc-pt-loop-entry ts-vtc-score-entry ts-vtc-pt-times ts-vtc-gt-times
       ts-vtc-score-time-arithmetic ts-vtc-scaling-entry ts-vtc-first-layer-probability-sweep-keeps-the-value-cache
       (:instance ts-kpage-the-first-attention-entry-contains-the-original-trained-key-or-value-for-each-head (v t))
       (:instance ts-aframe-every-score-loop-prefix-retains-the-original-key-and-value-cache-words
         (ell 0) (v t) (n (ts-awalk-span pos)) (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior)))
       (:instance ts-vtk-score-scaling-and-maximum-selection-retain-every-original-value-cache-word
         (ell 0) (n (ts-scale-span pos)) (pins (nthcdr (ts-gt-start pos) pins)) (prior (ts-mp-state-at (ts-gt-start pos) pins prior))))
  :in-theory (union-theories '(ts-gt-origin ts-kpage-reference ts-gt-start ts-gt-end
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e booleanp) (:e natp) (:e equal))
    (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defun-sk ts-vtc-earlier-values-defined-p (pos st)
 (forall (head col inner)
  (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (< col pos)
                (unsigned-byte-p 3 inner))
   (unsigned-byte-p 16 (ts-kbus-original t head col inner 0 st))))
 :rewrite :direct)
(local (defthmd ts-vtc-value-cache-model-word-binary
 (unsigned-byte-p 16 (loghead 16 word))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-vtc-value-cache-word-binary
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
              (ts-vtc-earlier-values-defined-p pos (ts-mp-state-at 109464 pins prior))
              (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos) (unsigned-byte-p 3 inner))
   (unsigned-byte-p 16 (ts-kbus-original t head col inner 0 (ts-vnt-entry-state pos pins prior))))
 :hints (("Goal" :cases ((equal col pos)) :use (ts-vtc-pt-times
    (:instance ts-vtc-the-first-layer-value-cache-at-accumulation-matches-its-original-trained-or-retained-word (ram nil))
    (:instance ts-vtc-earlier-values-defined-p-necc (st (ts-mp-state-at 109464 pins prior)))
    (:instance ts-vtc-value-cache-model-word-binary (word (ts-kwalk-model-word :v (ts-krd-row head inner) pos nil tape))))
  :in-theory (union-theories '(ts-kpage-reference unsigned-byte-p integer-range-p (:e expt) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtc-the-original-cache-copy-and-earlier-causal-values-establish-the-complete-value-input-vector
 (implies (and (ts-pt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
              (ts-vtc-earlier-values-defined-p pos (ts-mp-state-at 109464 pins prior)))
   (ts-vnt-values-defined-p pos (ts-vnt-entry-state pos pins prior)))
 :hints (("Goal" :use (
    (:instance ts-vtc-value-cache-word-binary
       (head (mv-nth 0 (ts-vnt-values-defined-p-witness pos (ts-vnt-entry-state pos pins prior))))
       (col (mv-nth 1 (ts-vnt-values-defined-p-witness pos (ts-vnt-entry-state pos pins prior))))
       (inner (mv-nth 2 (ts-vnt-values-defined-p-witness pos (ts-vnt-entry-state pos pins prior))))))
  :in-theory (union-theories '(ts-vnt-values-defined-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-vtc-no-earlier-values-at-first-position
 (ts-vtc-earlier-values-defined-p 0 prior)
 :hints (("Goal" :in-theory (union-theories '(ts-vtc-earlier-values-defined-p unsigned-byte-p integer-range-p
       (:e expt)) (theory 'minimal-theory))))))
(local (defthmd ts-vtc-no-earlier-keys-at-first-position
 (ts-atape-prior-keys-p 7 0 7 0 pins prior)
 :hints (("Goal" :expand ((:free (h i) (ts-atape-prior-keys-p h 0 i 0 pins prior)))
  :in-theory (union-theories '(ts-atape-prior-keys-p ts-atape-prior-key-p (:e ts-adot-bounded) (:e ts-adot-first)
       (:e ts-adot-h) (:e ts-adot-j) (:e ts-adot-i) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd ts-vtc-at-the-first-token-all-64-projection-lanes-are-determined-from-the-original-tape
 (let* ((end (ts-vnt-end 0)) (st (ts-mp-state-at end pins prior))
        (lane (ts-ac-source-word nil column st)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 column)
      (ts-nc-live-window-p end pins prior))
   (and (unsigned-byte-p 16 lane) (equal lane (ts-vnt-lane column 0 ram tape pins prior))
        (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 0 0 limit) (nth end pins) st))))
 :hints (("Goal" :use (ts-vtc-no-earlier-keys-at-first-position
   (:instance ts-vtc-no-earlier-values-at-first-position (prior (ts-mp-state-at 109464 pins prior)))
   (:instance ts-vtc-the-original-cache-copy-and-earlier-causal-values-establish-the-complete-value-input-vector (pos 0))
   (:instance ts-vnt-the-original-first-layer-tape-and-cached-values-determine-every-output-projection-lane (pos 0)))
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
