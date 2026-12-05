; Trace the first-layer scaled scores and maxima back to the original trained tape and same-history keys, removing every initial score or head-word premise.
(in-package "SV")
(include-book "fitted-trained-attention-scaled-score-matrix-and-head-maxima" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(defun ts-gt-start (pos) (+ 109976 (ts-awalk-span pos)))
(defun ts-gt-end (pos) (+ (ts-gt-start pos) (ts-scale-span pos)))
(defun ts-gt-origin (pos limit pins prior tape)
 (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (ts-gt-end pos) pins prior)))
(local (defthmd ts-gt-times
 (implies (ts-gt-origin pos limit pins prior tape)
 (and (ts-rwalk-domain 0 pos limit) (natp (ts-gt-start pos)) (natp (ts-scale-span pos)) (natp (ts-gt-end pos)) (<= (ts-gt-start pos) (ts-gt-end pos))))
 :hints (("Goal" :in-theory (e/d (ts-gt-origin ts-gt-start ts-gt-end ts-kwalk-tape-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span natp unsigned-byte-p integer-range-p)
  (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-gt-plus-zero (implies (natp n) (and (equal (+ 0 n) n) (equal (+ n 0) n))) :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-gt-loop
 (let ((k (ts-gt-start pos)))
 (implies (ts-gt-origin pos limit pins prior tape)
 (and (ts-cell-loop-p 0 pos limit (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-nc-live-window-p k pins prior))))
 :hints (("Goal" :use (ts-gt-times
  (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (ts-gt-start pos)) (n (ts-gt-end pos)))
  (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-gt-start pos)) (n (ts-scale-span pos)))
  ts-awalk-the-original-tape-reaches-score-scaling-at-its-exact-clock)
  :in-theory (union-theories '(ts-gt-origin ts-gt-start ts-gt-end ts-cell-loop-p ts-scale-point ts-awalk-point
    ts-gt-plus-zero acl2::nth-of-nthcdr acl2::nfix-when-natp (:e nfix) (:e binary-+) (:e natp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gt-low-40 (unsigned-byte-p 40 (loghead 40 x)) :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-gt-fold-bounded
 (unsigned-byte-p 40 (ts-atape-fold n h j pos ram tape pins prior))
 :hints (("Goal" :expand ((ts-atape-fold n h j pos ram tape pins prior)) :in-theory (union-theories '(ts-aframe-signed-update ts-gt-low-40 (:e unsigned-byte-p) (:e natp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-gt-index-bits
 (let ((head (loghead 3 h)) (col (loghead 7 j)))
 (and (unsigned-byte-p 4 head) (unsigned-byte-p 10 (logapp 7 col head)) (equal (logtail 7 (logapp 7 col head)) head) (equal (loghead 7 (logapp 7 col head)) col))) :rule-classes nil))
(local (defthmd ts-gt-index
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col))
 (and (unsigned-byte-p 4 head) (unsigned-byte-p 10 (logapp 7 col head)) (equal (logtail 7 (logapp 7 col head)) head) (equal (loghead 7 (logapp 7 col head)) col)))
 :hints (("Goal" :use ((:instance ts-gt-index-bits (h head) (j col))) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-gt-input
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-cell-coordinates-p head col 0 pos limit) (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
  (ts-hmax-inputs head col (ts-mp-state-at (ts-gt-start pos) pins prior)))
 :hints (("Goal" :use (ts-gt-index ts-gt-loop
  (:instance ts-ahinit-the-trained-tape-reaches-score-scaling-with-all-eight-maximum-sentinels-and-zero-sums (bank :max) (probe head))
  (:instance ts-atape-the-original-tape-and-retained-keys-determine-the-complete-first-layer-score-matrix (probe (logapp 7 col head)) (ram nil))
  (:instance ts-gt-fold-bounded (n 8) (h head) (j col) (ram nil)))
  :in-theory (union-theories '(ts-gt-origin ts-gt-start ts-cell-coordinates-p ts-hmax-inputs (:e ts-ahead-width) (:e ts-ahinit-value) (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-gt-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (limit (loghead 7 e)))
 (implies (ts-cell-coordinates-p head col 0 pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) 0 pos limit))))) :rule-classes nil))
(local (defthmd ts-gt-bounds
 (implies (ts-cell-coordinates-p head col 0 pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) 0 pos limit))))
 :hints (("Goal" :use ((:instance ts-gt-bounds-bits (h head) (c col) (p pos) (e limit))) :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-gt-enumerate (head col pos)
 (declare (xargs :measure (+ (* 128 (nfix head)) (nfix col)) :hints (("Goal" :in-theory (enable ts-aclr-first ts-aclr-prev-head ts-aclr-prev-col natp zp nfix)))))
 (if (and (natp head) (natp col) (natp pos) (< pos 128) (not (ts-aclr-first head col)))
   (1+ (ts-gt-enumerate (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) pos)) 0)))
(local (defthmd ts-gt-all-inputs
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-cell-coordinates-p head col 0 pos limit) (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
 (ts-grid-inputs-through head col pos (ts-mp-state-at (ts-gt-start pos) pins prior)))
 :hints (("Goal" :induct (ts-gt-enumerate head col pos) :in-theory (union-theories '((:induction ts-gt-enumerate)) (theory 'minimal-theory)))
 ("Subgoal *1/1" :use (ts-gt-bounds ts-gt-input) :expand ((:free (st) (ts-grid-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/2" :use (ts-gt-bounds ts-gt-input) :expand ((:free (st) (ts-grid-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/3" :use (ts-gt-bounds ts-gt-input) :expand ((:free (st) (ts-grid-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/4" :use (ts-gt-bounds ts-gt-input) :expand ((:free (st) (ts-grid-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/5" :use (ts-gt-bounds ts-gt-input) :expand ((:free (st) (ts-grid-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/6" :use (ts-gt-bounds ts-gt-input) :expand ((:free (st) (ts-grid-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defun ts-gt-max-fold (n head pos ram tape pins prior)
 (if (zp n) (ts-ahinit-value :max)
  (ts-hmax-word (ts-gt-max-fold (1- n) head pos ram tape pins prior) (ts-scw-scaled (ts-atape-fold 8 head (1- n) pos ram tape pins prior)))))
(local (defthmd ts-gt-prev
 (implies (and (posp n) (unsigned-byte-p 7 pos) (<= n (1+ pos))) (and (natp (1- n)) (unsigned-byte-p 7 (1- n)) (<= (1- n) pos) (<= (1- n) (1+ pos))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-gt-fold
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior) (unsigned-byte-p 3 head) (natp n) (<= n (1+ pos)))
 (equal (ts-grid-max-fold n head (ts-mp-state-at (ts-gt-start pos) pins prior)) (ts-gt-max-fold n head pos ram tape pins prior)))
 :hints (("Goal" :induct (ts-gt-max-fold n head pos ram tape pins prior) :in-theory (union-theories '((:induction ts-gt-max-fold) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-gt-times ts-gt-loop ts-gt-prev (:instance ts-gt-index (col (1- n)))
   (:instance ts-atape-the-original-tape-and-retained-keys-determine-the-complete-first-layer-score-matrix (probe (logapp 7 (1- n) head))))
   :expand ((:free (st) (ts-grid-max-fold n head st)) (ts-gt-max-fold n head pos ram tape pins prior))
   :in-theory (union-theories '(ts-gt-origin ts-gt-start ts-rwalk-domain posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :use (ts-gt-loop (:instance ts-gt-index (col 0))
   (:instance ts-ahinit-the-trained-tape-reaches-score-scaling-with-all-eight-maximum-sentinels-and-zero-sums (bank :max) (probe head)))
   :expand ((:free (st) (ts-grid-max-fold 0 head st)) (ts-gt-max-fold 0 head pos ram tape pins prior))
   :in-theory (union-theories '(ts-gt-origin ts-gt-start natp zp (:e zp) (:e ts-ahead-width) (:e member-equal) (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-gt-last
 (implies (ts-gt-origin pos limit pins prior tape)
  (and (ts-cell-coordinates-p 7 pos 0 pos limit) (natp (1+ pos)) (<= (1+ pos) (1+ pos))))
 :hints (("Goal" :use (ts-gt-times) :in-theory (e/d (ts-cell-coordinates-p ts-rwalk-domain unsigned-byte-p integer-range-p natp) (ts-gt-origin))))))
(defthmd ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop
 (let* ((end (ts-gt-end pos)) (next (ts-mp-state-at end pins prior)) (entry (ts-mp-state-at 109976 pins prior)))
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
     (unsigned-byte-p 10 probe) (unsigned-byte-p 3 head))
 (and (equal (ts-ard-word :score probe next)
   (if (<= (loghead 7 probe) pos) (ts-scw-scaled (ts-atape-fold 8 (logtail 7 probe) (loghead 7 probe) pos ram tape pins prior)) (ts-ard-word :score probe entry)))
  (equal (ts-ahead-word :max 48 head next) (ts-gt-max-fold (1+ pos) head pos ram tape pins prior))
  (equal (ts-ahead-word :sum 40 head next) 0))))
 :hints (("Goal" :use (ts-gt-loop ts-gt-times ts-gt-last (:instance ts-gt-all-inputs (head 7) (col pos))
  (:instance ts-gt-fold (n (1+ pos))) (:instance ts-gt-index (col 0))
  (:instance ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum (hprobe head) (ell 0)
     (prior (ts-mp-state-at (ts-gt-start pos) pins prior)) (pins (nthcdr (ts-gt-start pos) pins)))
  ts-atape-the-original-tape-and-retained-keys-determine-the-complete-first-layer-score-matrix
  (:instance ts-ahinit-the-trained-tape-reaches-score-scaling-with-all-eight-maximum-sentinels-and-zero-sums (bank :sum) (probe head)))
 :in-theory (union-theories '(ts-gt-origin ts-gt-start ts-gt-end ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
   unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal) (:e natp) (:e ts-ahead-width) (:e ts-ahinit-value) (:e member-equal))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-gt-no-earlier-keys
 (ts-atape-prior-keys-p 7 0 7 0 pins prior)
 :hints (("Goal" :expand ((:free (h i) (ts-atape-prior-keys-p h 0 i 0 pins prior))) :in-theory (union-theories '(ts-atape-prior-keys-p ts-atape-prior-key-p (:e ts-adot-bounded) (:e ts-adot-first)
       (:e ts-adot-h) (:e ts-adot-j) (:e ts-adot-i) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-gt-self
 (equal (ts-atape-fold n head pos pos ram tape pins prior) (ts-atape-self-fold n head pos ram tape))
 :hints (("Goal" :induct (ts-atape-self-fold n head pos ram tape)
   :in-theory (union-theories '(ts-atape-self-fold ts-atape-fold ts-kpage-reference (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-gt-self-max
 (equal (logext 48 (ts-hmax-word (ts-ahinit-value :max) score)) (logext 40 score)) :rule-classes nil))
(defthmd ts-gt-at-the-first-token-the-scaled-score-and-signed-maximum-equal-the-trained-self-dot-product
 (let* ((next (ts-mp-state-at 111832 pins prior)) (row (logapp 7 0 head))
        (value (ts-cell-ref-scale (ts-atape-self-fold 8 head 0 ram tape))))
 (implies (and (ts-kwalk-tape-entry-p 0 limit pins prior tape) (ts-nc-live-window-p 111832 pins prior) (unsigned-byte-p 3 head))
   (and (equal (logext 40 (ts-ard-word :score row next)) value) (equal (logext 48 (ts-ahead-word :max 48 head next)) value)
        (equal (ts-ahead-word :sum 40 head next) 0))))
 :hints (("Goal" :use ((:instance ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop (pos 0) (probe (logapp 7 0 head)))
  ts-gt-no-earlier-keys (:instance ts-gt-self (pos 0) (n 8)) (:instance ts-gt-index (col 0))
  (:instance ts-gt-self-max (score (ts-scw-scaled (ts-atape-self-fold 8 head 0 ram tape))))
  (:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide (word (ts-atape-self-fold 8 head 0 ram tape))))
 :expand ((ts-gt-max-fold 1 head 0 ram tape pins prior) (ts-gt-max-fold 0 head 0 ram tape pins prior))
 :in-theory (union-theories '(ts-gt-origin (:e ts-gt-end) (:e unsigned-byte-p) (:e equal) (:e zp) (:e binary-+) (:e <)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))
