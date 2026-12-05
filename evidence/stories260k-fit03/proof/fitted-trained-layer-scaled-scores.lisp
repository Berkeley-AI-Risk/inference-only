; Bind scaled fitted attention words to the independent executable program.
(in-package "SV")
(include-book "fitted-trained-layer-score-dot-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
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

(local (defun ts-lscale-range-induct (n inner)
 (if (zp n) inner (ts-lscale-range-induct (1- n) (1+ inner)))))
(local (defthmd ts-lscale-reference-score-operands-fit
 (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape)
               (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos)
               (natp inner) (natp n) (<= (+ n inner) 8))
  (acl2::s14-dot-inputsp (acl2::s14-score-terms n inner head col ell ram (acl2::stories260k-fixed-rom) tape) 16 16))
 :hints (("Goal" :induct (ts-lscale-range-induct n inner)
    :in-theory (union-theories '((:induction ts-lscale-range-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-latt-score-inputs-agree-p-necc)
    :expand ((acl2::s14-score-terms n inner head col ell ram (acl2::stories260k-fixed-rom) tape)
         (:free (q k rest) (acl2::s14-dot-inputsp (cons (list q k) rest) 16 16)))
    :in-theory (e/d (ts-latt-point-p ts-latt-model-query ts-latt-model-cache ts-rmodel-read
        natp zp unsigned-byte-p integer-range-p)
        (acl2::tp-read floor acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(acl2::s14-score-terms acl2::s14-dot-inputsp ts-latt-point-p natp zp (:e zp))
       (theory 'minimal-theory))))))

(defun ts-lscale-reference-dot (head col ell ram tape)
 (acl2::s14-dot-scan (acl2::s14-score-terms 8 0 head col ell ram (acl2::stories260k-fixed-rom) tape) 0))
(defun ts-lscale-reference-after (ell pos ram tape)
 (acl2::tp-run-plan (take 3 (nthcdr 2 (acl2::tp-attend ell pos))) ram (acl2::stories260k-fixed-rom) tape))

(defthmd ts-lscale-the-executable-score-fits-and-rescales-to-the-reference-probability-input
 (let* ((doc (ts-lscale-reference-dot head col ell ram tape))
        (scaled (acl2::s14-scaled-score doc))
        (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape) (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos)
            (ts-latt-point-p head col 0 pos))
   (and (signed-byte-p 40 doc)
        (equal (acl2::tp-read (list :score head col) after (acl2::stories260k-fixed-rom) tape) scaled)
        (acl2::s14-mag-at-most scaled 11863040) (signed-byte-p 40 scaled))))
 :hints (("Goal" :use ((:instance ts-lscale-reference-score-operands-fit (inner 0) (n 8))
     (:instance acl2::s14-real-clear-dot-and-rescale-blocks-fit-every-score-bank
       (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::ell ell) (acl2::pos pos)
       (acl2::h head) (acl2::j col) (acl2::ram ram) (acl2::tape tape)))
    :in-theory (union-theories '(ts-latt-point-p ts-lscale-reference-dot ts-lscale-reference-after
      natp (:e natp) unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lscale-the-physical-score-scaling-is-reference-signed-scaling
 (implies (signed-byte-p 40 dot)
  (equal (logext 40 (ts-scw-scaled (loghead 40 dot))) (acl2::s14-scaled-score dot)))
 :hints (("Goal" :use ((:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide
      (word (loghead 40 dot))))
    :in-theory (union-theories '(ts-cell-ref-scale acl2::s14-scaled-score acl2::s14-m1-op acl2::tp-value
       bitops::cancel-loghead-under-logext acl2::logext-identity car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e max) (:e posp) (:e nfix) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-lscale-origin-p (ell pos limit pins prior ram tape)
 (and (ts-aslot-entry-p ell pos limit pins prior)
      (ts-latt-score-inputs-agree-p ell pos prior ram tape)
      (ts-nc-live-window-p (+ (ts-awalk-span pos) (ts-scale-span pos)) pins prior)))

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

(defthmd ts-lscale-the-fitted-datapath-computes-the-executable-scaled-score-for-every-causal-position
 (let* ((n (ts-awalk-span pos)) (end (+ n (ts-scale-span pos)))
        (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
    (equal (logext 40 (ts-aframe-score head col (ts-mp-state-at end pins prior)))
           (acl2::tp-read (list :score head col) after (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-enter-scaling
    (:instance ts-lscale-grid-through (head 7) (col pos))
    (:instance ts-latt-index (h head) (j col))
    ts-latt-the-fitted-score-matrix-matches-the-executable-dot-products
    ts-lscale-the-executable-score-fits-and-rescales-to-the-reference-probability-input
    (:instance ts-lscale-the-physical-score-scaling-is-reference-signed-scaling (dot (ts-lscale-reference-dot head col ell ram tape)))
    (:instance ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum
      (probe (logapp 7 col head)) (hprobe 0) (pins (nthcdr (ts-awalk-span pos) pins)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior))))
   :in-theory (union-theories '(ts-lscale-origin-p ts-lscale-reference-dot ts-latt-point-p ts-rwalk-domain ts-aframe-score
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e unsigned-byte-p) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller
 (let* ((n (ts-awalk-span pos)) (end (+ n (ts-scale-span pos)))
        (original (ts-mp-state-at n pins prior)) (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (unsigned-byte-p 3 head))
    (and (equal (ts-ahead-word :max 48 head out) (ts-grid-max-fold (1+ pos) head original))
         (equal (ts-ahead-word :sum 40 head out) 0)
         (ts-resreg-state-p (ts-scale-point 47 0 0 0 ell pos limit) (nth end pins) out))))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-enter-scaling
    (:instance ts-lscale-grid-through (head 7) (col pos))
    ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer
    (:instance ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum
      (probe 0) (hprobe head) (pins (nthcdr (ts-awalk-span pos) pins)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
    (:instance ts-scale-all-eight-heads-reach-the-exponential-loop-after-1152-clocks-per-causal-position
      (pins (nthcdr (ts-awalk-span pos) pins)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior))))
   :in-theory (union-theories '(ts-lscale-origin-p ts-latt-point-p ts-rwalk-domain ts-cell-loop-p
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr acl2::nfix-when-natp fix-of-number acl2::commutativity-of-+ acl2::unicity-of-0 (:e loghead)
      unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lscale-the-exponential-entry-retains-the-original-value-cache-and-residual
 (let* ((n (ts-awalk-span pos)) (end (+ n (ts-scale-span pos)))
        (out (ts-mp-state-at end pins prior)))
  (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
    (and (equal (ts-kbus-original t head col inner ell out) (ts-kbus-original t head col inner ell prior))
         (implies (unsigned-byte-p 6 probe) (equal (ts-x-word probe out) (ts-x-word probe prior))))))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-enter-scaling
    ts-vtx-the-full-score-traversal-holds-every-residual-word
    (:instance ts-aframe-every-score-loop-prefix-retains-the-original-key-and-value-cache-words (n (ts-awalk-span pos)) (v t))
    (:instance ts-vtk-score-scaling-and-maximum-selection-retain-every-original-value-cache-word
      (n (ts-scale-span pos)) (pins (nthcdr (ts-awalk-span pos) pins)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
    (:instance ts-vtx-score-scaling-and-head-maximum-clocks-hold-every-residual-word
      (pins (nthcdr (ts-awalk-span pos) pins)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior))))
   :in-theory (union-theories '(ts-lscale-origin-p ts-cell-loop-p ts-vtk-scale-entry-p
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e booleanp) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
