; Show equality of fitted and executable head maxima by proving both bounds.
(in-package "SV")
(include-book "fitted-trained-layer-scaled-scores" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defthmd ts-lscale-domain
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp (ts-awalk-span pos)) (natp (ts-scale-span pos))
       (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-lscale-origin-p ts-aslot-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span
        natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-resreg-state-p))))))

(local (defthmd ts-lscale-the-physical-score-scaling-is-reference-signed-scaling
 (implies (signed-byte-p 40 dot)
  (equal (logext 40 (ts-scw-scaled (loghead 40 dot))) (acl2::s14-scaled-score dot)))
 :hints (("Goal" :use ((:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide
      (word (loghead 40 dot))))
    :in-theory (union-theories '(ts-cell-ref-scale acl2::s14-scaled-score acl2::s14-m1-op acl2::tp-value
       bitops::cancel-loghead-under-logext acl2::logext-identity car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e max) (:e posp) (:e nfix) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-lmax-count (n) (if (zp n) 0 (1+ (ts-lmax-count (1- n))))))
(defun ts-lmax-old-score (head col prior)
  (logext 40 (ts-scw-scaled (ts-aframe-score head col prior))))
(defun ts-lmax-fold (n head prior)
  (logext 48 (ts-grid-max-fold n head prior)))
(local (defthmd ts-lmax-one-update
 (implies (posp n)
  (equal (ts-lmax-fold n head prior)
   (max (ts-lmax-fold (1- n) head prior) (ts-lmax-old-score head (1- n) prior))))
 :hints (("Goal" :expand ((ts-grid-max-fold n head prior))
   :in-theory (e/d (ts-lmax-fold ts-hmax-word ts-lmax-old-score ts-aframe-score bitops::cancel-loghead-under-logext acl2::logext-identity
     signed-byte-p integer-range-p max) (logext loghead ts-scw-scaled ts-ard-word ts-ahead-word))))))
(local (defthmd ts-lmax-no-update
 (equal (ts-lmax-fold 0 head prior) (logext 48 (ts-ahead-word :max 48 head prior)))
 :hints (("Goal" :expand ((ts-grid-max-fold 0 head prior))
     :in-theory (union-theories '(ts-lmax-fold (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-lmax-one-update-upper
 (implies (and (posp n) (integerp upper) (<= (ts-lmax-fold (1- n) head prior) upper)
                (<= (ts-lmax-old-score head (1- n) prior) upper))
  (<= (ts-lmax-fold n head prior) upper))
 :hints (("Goal" :use (ts-lmax-one-update)
   :in-theory (union-theories '(max) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lmax-fold-dominates-the-initial-sentinel
 (implies (natp n)
    (<= (ts-lmax-fold 0 head prior) (ts-lmax-fold n head prior)))
 :hints (("Goal" :induct (ts-lmax-count n)
     :in-theory (union-theories '((:induction ts-lmax-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lmax-one-update)
    :in-theory (union-theories '(posp natp max (:e binary-+) (:e <) (:e equal) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(natp zp (:e zp) (:e <)) (theory 'minimal-theory))))))

(local (defthmd ts-lmax-fold-dominates-each-causal-score
 (implies (and (natp n) (natp col) (< col n))
    (<= (ts-lmax-old-score head col prior) (ts-lmax-fold n head prior)))
 :hints (("Goal" :induct (ts-lmax-count n)
     :in-theory (union-theories '((:induction ts-lmax-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal col (1- n)))
    :use (ts-lmax-one-update)
    :in-theory (union-theories '(posp natp max (:e binary-+) (:e <) (:e equal) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(natp zp (:e zp) (:e <)) (theory 'minimal-theory))))))

(local (defthmd ts-lmax-causal-col-before
 (implies (and (natp n) (<= n (1+ pos)) (unsigned-byte-p 7 pos) (posp n))
  (and (natp (1- n)) (<= (1- n) (1+ pos)) (unsigned-byte-p 7 (1- n)) (<= (1- n) pos)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(defun ts-lmax-reference-before (ell pos ram tape)
 (let ((rom (acl2::stories260k-fixed-rom)))
   (acl2::s14-score-phase-state :dot ell pos
     (acl2::s14-score-phase-state :clear ell pos ram rom tape) rom tape)))

(local (defthmd ts-lmax-reference-probability-state
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (ts-lmax-reference-before ell pos ram tape)))
  (equal (ts-lscale-reference-after ell pos ram tape)
         (acl2::s14-score-phase-state :scale ell pos before rom tape)))
 :hints (("Goal" :in-theory (e/d (ts-lmax-reference-before ts-lscale-reference-after
       acl2::s14-score-phase-state acl2::s14-score-phase-block acl2::tp-run-plan acl2::tp-attend acl2::tp-block)
      (acl2::tp-run-block acl2::tp-count acl2::s14-reference-span-is-the-m1-block-suffix
       acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(local (defthmd ts-lmax-reference-span
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (ts-lmax-reference-before ell pos ram tape)))
 (implies (and (natp ell) (natp pos))
   (equal (ts-lscale-reference-after ell pos ram tape)
          (acl2::s14-run-score-cells (* 8 (1+ pos)) 0 :scale ell pos before rom tape))))
 :hints (("Goal" :use (ts-lmax-reference-probability-state
   (:instance acl2::s14-real-score-cells-follow-the-original-program-order
     (acl2::phase :scale) (acl2::n (* 8 (1+ pos))) (acl2::r 0) (acl2::ell ell) (acl2::pos pos)
     (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape) (acl2::ram (ts-lmax-reference-before ell pos ram tape)))
   (:instance acl2::s14-reference-span-is-the-m1-block-suffix
      (acl2::n (* 24 (1+ pos))) (acl2::block (acl2::s14-score-phase-block :scale ell pos))
      (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape) (acl2::ram (ts-lmax-reference-before ell pos ram tape)))
   (:instance acl2::s14-real-score-block-counts (acl2::phase :scale) (acl2::ell ell) (acl2::pos pos)))
   :in-theory (e/d (acl2::s14-score-phase-width acl2::s14-score-phase-state)
       (acl2::s14-real-score-block-counts acl2::s14-reference-span-is-the-m1-block-suffix
        acl2::s14-score-phase-block acl2::tp-run-block acl2::tp-count acl2::s14-run-score-cells acl2::s14-reference-span
        ts-lmax-reference-before ts-lscale-reference-after acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
   :do-not-induct t))))

(local (defthmd ts-lmax-reference-before-retains-max
 (let ((rom (acl2::stories260k-fixed-rom))
       (prefix (take 2 (nthcdr 2 (acl2::tp-attend ell pos)))))
   (equal (acl2::tp-read (list :max h) (acl2::tp-run-plan prefix ram rom tape) rom tape)
          (acl2::tp-read (list :max h) ram rom tape)))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
      (acl2::addr (list :max h)) (acl2::plan (take 2 (nthcdr 2 (acl2::tp-attend ell pos)))) (acl2::ram ram)
      (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (e/d (acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank acl2::tp-attend acl2::tp-block)
      (acl2::tp-read acl2::tp-run-plan acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom))) :do-not-induct t))))

(local (defthmd ts-lmax-reference-before-is-this-prefix
 (equal (ts-lmax-reference-before ell pos ram tape)
      (acl2::tp-run-plan (take 2 (nthcdr 2 (acl2::tp-attend ell pos))) ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :in-theory (e/d (ts-lmax-reference-before acl2::s14-score-phase-state acl2::s14-score-phase-block acl2::tp-attend acl2::tp-block acl2::tp-run-plan)
      (acl2::tp-run-block acl2::tp-count acl2::s14-reference-span-is-the-m1-block-suffix
       acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(local (defthmd ts-lmax-logical-max-at-scale-entry
 (let ((rom (acl2::stories260k-fixed-rom)))
  (equal (acl2::tp-read (list :max h) (ts-lmax-reference-before ell pos ram tape) rom tape)
         (acl2::tp-read (list :max h) ram rom tape)))
 :hints (("Goal" :use (ts-lmax-reference-before-retains-max ts-lmax-reference-before-is-this-prefix)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lmax-reference-clock-count
 (implies (natp pos) (natp (* 8 (1+ pos))))
 :hints (("Goal" :in-theory (enable natp)))))

(local (defthmd ts-lmax-probability-entry-reference-bounds
 (let* ((rom (acl2::stories260k-fixed-rom)) (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (natp ell) (natp pos) (natp head) (< head 8) (natp col) (<= col pos))
    (and (<= (acl2::tp-read (list :max head) ram rom tape) (acl2::tp-read (list :max head) after rom tape))
         (<= (acl2::tp-read (list :score head col) after rom tape) (acl2::tp-read (list :max head) after rom tape)))))
 :hints (("Goal" :use (ts-lmax-reference-span ts-lmax-reference-probability-state ts-lmax-reference-clock-count (:instance ts-lmax-logical-max-at-scale-entry (h head))
   (:instance acl2::s14-real-head-maximum-only-increases-during-rescale
       (acl2::r 0) (acl2::n (* 8 (1+ pos))) (acl2::h head) (acl2::ell ell) (acl2::pos pos)
       (acl2::ram (ts-lmax-reference-before ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
   (:instance acl2::s14-complete-score-rescale-dominates-the-actual-stored-head-score
       (acl2::h head) (acl2::j col) (acl2::ell ell) (acl2::pos pos)
       (acl2::ram (ts-lmax-reference-before ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '((:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lmax-old-score-is-the-executable-scaled-score
 (let* ((n (ts-awalk-span pos)) (rom (acl2::stories260k-fixed-rom))
        (after (ts-lscale-reference-after ell pos ram tape)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
   (equal (ts-lmax-old-score head col (ts-mp-state-at n pins prior))
          (acl2::tp-read (list :score head col) after rom tape))))
 :hints (("Goal" :use (ts-lscale-domain ts-latt-the-fitted-score-matrix-matches-the-executable-dot-products
     ts-lscale-the-executable-score-fits-and-rescales-to-the-reference-probability-input
     (:instance ts-lscale-the-physical-score-scaling-is-reference-signed-scaling (dot (ts-lscale-reference-dot head col ell ram tape))))
   :in-theory (union-theories '(ts-lscale-origin-p ts-lscale-reference-dot ts-latt-point-p ts-lmax-old-score ts-rwalk-domain)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lmax-sentinel-fitted
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (unsigned-byte-p 3 head))
  (equal (ts-lmax-fold 0 head (ts-mp-state-at (ts-awalk-span pos) pins prior)) -1099511627776))
 :hints (("Goal" :use (ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer
       (:instance ts-lmax-no-update (prior (ts-mp-state-at (ts-awalk-span pos) pins prior))))
    :in-theory (union-theories '(ts-lscale-origin-p (:e ts-ahinit-value) (:e logext)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-lmax-initial-reference-p (head ram tape)
 (equal (acl2::tp-read (list :max head) ram (acl2::stories260k-fixed-rom) tape) -1099511627776))

(local (defthmd ts-lmax-is-bounded-by-the-reference-head-maximum
 (let* ((end (ts-mp-state-at (ts-awalk-span pos) pins prior)) (after (ts-lscale-reference-after ell pos ram tape))
        (max-ref (acl2::tp-read (list :max head) after (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-lmax-initial-reference-p head ram tape)
                (unsigned-byte-p 3 head) (natp n) (<= n (1+ pos)))
   (<= (ts-lmax-fold n head end) max-ref)))
 :hints (("Goal" :induct (ts-lmax-count n)
   :in-theory (union-theories '((:induction ts-lmax-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lscale-domain ts-lmax-causal-col-before
      (:instance ts-lmax-probability-entry-reference-bounds (col (1- n)))
      (:instance ts-lmax-old-score-is-the-executable-scaled-score (col (1- n)))
      (:instance ts-lmax-one-update-upper (prior (ts-mp-state-at (ts-awalk-span pos) pins prior))
         (upper (acl2::tp-read (list :max head) (ts-lscale-reference-after ell pos ram tape) (acl2::stories260k-fixed-rom) tape))))
    :in-theory (union-theories '(ts-latt-point-p ts-rwalk-domain ts-lmax-initial-reference-p natp posp zp
       unsigned-byte-p integer-range-p (:e expt) (:type-prescription ts-head-logit-reference-reads-are-integers) (:type-prescription ts-lmax-fold) (:type-prescription ts-lmax-old-score)
       (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use (ts-lmax-sentinel-fitted ts-lscale-domain (:instance ts-lmax-probability-entry-reference-bounds (col 0)))
    :in-theory (union-theories '(ts-lmax-initial-reference-p ts-rwalk-domain natp zp unsigned-byte-p integer-range-p (:e expt) (:e <) (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lmax-fitted-fold-bounds-the-reference-score
 (let* ((st (ts-mp-state-at (ts-awalk-span pos) pins prior)) (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
    (<= (acl2::tp-read (list :score head col) after (acl2::stories260k-fixed-rom) tape)
        (ts-lmax-fold (1+ pos) head st))))
 :hints (("Goal" :use (ts-lscale-domain ts-lmax-old-score-is-the-executable-scaled-score
    (:instance ts-lmax-fold-dominates-each-causal-score (n (1+ pos)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior))))
  :in-theory (union-theories '(ts-latt-point-p ts-rwalk-domain natp unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-lmax-flat-count (n row)
 (if (zp n) row (ts-lmax-flat-count (1- n) (1+ row)))))

(local (defthmd ts-lmax-reference-col-width
 (implies (and (natp col) (<= col pos) (unsigned-byte-p 7 pos)) (unsigned-byte-p 7 col))
 :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lmax-flat-rows-below-the-fitted-maximum
 (let* ((st (ts-mp-state-at (ts-awalk-span pos) pins prior))
        (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape)
                (unsigned-byte-p 3 head) (natp n) (natp row))
    (acl2::s14-stored-head-scores-below n row head pos after (acl2::stories260k-fixed-rom) tape
       (ts-lmax-fold (1+ pos) head st))))
 :hints (("Goal" :induct (ts-lmax-flat-count n row)
     :in-theory (union-theories '((:induction ts-lmax-flat-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lscale-domain
     (:instance acl2::s14-flat-score-index-recomposes (acl2::r row) (acl2::pos pos))
     (:instance ts-lmax-reference-col-width (col (acl2::s14-score-time row pos)))
     (:instance ts-lmax-fitted-fold-bounds-the-reference-score (col (acl2::s14-score-time row pos))))
    :expand ((:free (r after upper) (acl2::s14-stored-head-scores-below n r head pos after (acl2::stories260k-fixed-rom) tape upper)))
    :in-theory (union-theories '(acl2::s14-flat-score-key ts-latt-point-p ts-rwalk-domain acl2::unsigned-byte-p-forward
       natp zp (:e binary-+) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(acl2::s14-stored-head-scores-below natp zp (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-lmax-reference-head-maximum-is-bounded-by-the-fitted-fold
 (let* ((st (ts-mp-state-at (ts-awalk-span pos) pins prior))
        (rom (acl2::stories260k-fixed-rom)) (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-lmax-initial-reference-p head ram tape)
                (unsigned-byte-p 3 head))
    (<= (acl2::tp-read (list :max head) after rom tape) (ts-lmax-fold (1+ pos) head st))))
 :hints (("Goal" :use (ts-lscale-domain ts-lmax-reference-span ts-lmax-reference-clock-count ts-lmax-sentinel-fitted
    (:instance ts-lmax-logical-max-at-scale-entry (h head))
    (:instance ts-lmax-fold-dominates-the-initial-sentinel (n (1+ pos)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
    (:instance ts-lmax-flat-rows-below-the-fitted-maximum (n (* 8 (1+ pos))) (row 0))
    (:instance acl2::s14-actual-head-maximum-never-exceeds-the-upper-bound-of-its-stored-scores
       (acl2::n (* 8 (1+ pos))) (acl2::r 0) (acl2::h head) (acl2::ell ell) (acl2::pos pos)
       (acl2::ram (ts-lmax-reference-before ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)
       (acl2::upper (ts-lmax-fold (1+ pos) head (ts-mp-state-at (ts-awalk-span pos) pins prior)))))
    :in-theory (union-theories '(ts-lmax-initial-reference-p ts-rwalk-domain acl2::unsigned-byte-p-forward
       natp (:type-prescription ts-lmax-fold) (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lmax-the-fitted-head-maximum-matches-the-executable-probability-state
 (let* ((end (+ (ts-awalk-span pos) (ts-scale-span pos))) (out (ts-mp-state-at end pins prior))
        (rom (acl2::stories260k-fixed-rom)) (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-lmax-initial-reference-p head ram tape)
                (unsigned-byte-p 3 head))
    (equal (logext 48 (ts-ahead-word :max 48 head out)) (acl2::tp-read (list :max head) after rom tape))))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller
    ts-lmax-reference-head-maximum-is-bounded-by-the-fitted-fold
    (:instance ts-lmax-is-bounded-by-the-reference-head-maximum (n (1+ pos))))
    :in-theory (union-theories '(ts-lmax-fold ts-rwalk-domain natp acl2::unsigned-byte-p-forward
          (:type-prescription ts-head-logit-reference-reads-are-integers) (:type-prescription acl2::logext-type) (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
