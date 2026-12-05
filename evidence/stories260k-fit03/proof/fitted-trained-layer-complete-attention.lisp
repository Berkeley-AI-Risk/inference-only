; Follow the fitted attention clocks through all 64 reference projection inputs.
(in-package "SV")
(include-book "fitted-trained-layer-score-through-probability" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-lscale-domain
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp (ts-awalk-span pos)) (natp (ts-scale-span pos))
       (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-lscale-origin-p ts-aslot-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span
        natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-resreg-state-p))))))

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

(local (defthmd ts-lvalue-domain
 (implies (ts-vframe-entry-p ell pos limit pins prior) (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-vframe-entry-p ts-rwalk-domain) (theory 'minimal-theory))))))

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

(defun ts-latt-clock-span (pos) (+ (ts-lprob-layer-span pos) (ts-vwalk-span pos) 8192))
(defun ts-latt-from-score-p (ell pos limit pins prior ram tape)
 (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
      (ts-lprob-initial-reference-heads-p ram tape)
      (ts-lprob-values-agree-p ell pos prior ram tape)
      (ts-nc-live-window-p (ts-latt-clock-span pos) pins prior)))

(defun-sk ts-latt-reference-sums-zero-p (ram tape)
 (forall (head)
  (implies (unsigned-byte-p 3 head) (equal (ts-rmodel-read :sum head ram tape) 0)))
 :rewrite :direct)

(local (defthmd ts-latt-real-score-blocks-retain-the-sum
 (equal (ts-rmodel-read :sum head (ts-lscale-reference-after ell pos ram tape) tape)
        (ts-rmodel-read :sum head ram tape))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
      (acl2::addr (list :sum head)) (acl2::plan (take 3 (nthcdr 2 (acl2::tp-attend ell pos))))
      (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (e/d (ts-rmodel-read ts-lscale-reference-after acl2::s14-plan-does-not-write-bank
         acl2::s14-body-does-not-write-bank acl2::tp-attend acl2::tp-block)
      (acl2::tp-read acl2::tp-run-plan acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom))) :do-not-induct t))))

(local (defthmd ts-latt-clock-geometry
 (implies (ts-latt-from-score-p ell pos limit pins prior ram tape)
   (and (ts-rwalk-domain ell pos limit) (natp (ts-lprob-layer-span pos))
        (natp (ts-vwalk-span pos)) (natp (+ (ts-vwalk-span pos) 8192))
        (natp (ts-latt-clock-span pos))
        (equal (+ (ts-lprob-layer-span pos) (+ (ts-vwalk-span pos) 8192)) (ts-latt-clock-span pos))
        (<= (+ (ts-lprob-layer-span pos) (ts-vwalk-span pos)) (ts-latt-clock-span pos))))
 :hints (("Goal" :use (ts-lprob-original-time)
  :in-theory (e/d (ts-latt-from-score-p ts-latt-clock-span ts-rwalk-domain ts-vwalk-span natp unsigned-byte-p integer-range-p)
                  (ts-lprob-layer-origin-p ts-lprob-layer-span ts-nc-live-window-p))))))

(local (defthmd ts-latt-value-entry-coordinate
 (equal (ts-eprob-point 50 0 0 0 ell pos limit) (ts-vwalk-point 50 0 0 0 0 ell pos limit))
 :hints (("Goal" :in-theory (enable ts-eprob-point ts-vwalk-point)))))

(local (defthmd ts-latt-value-entry-fitted
 (let ((k (ts-lprob-layer-span pos)))
 (implies (ts-latt-from-score-p ell pos limit pins prior ram tape)
   (and (ts-vframe-entry-p ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))
        (ts-nc-live-window-p (+ (ts-vwalk-span pos) 8192) (nthcdr k pins) (ts-mp-state-at k pins prior)))))
 :hints (("Goal" :use (ts-latt-clock-geometry ts-latt-value-entry-coordinate
     (:instance ts-lprob-the-complete-score-and-probability-prefix-delivers-the-controller-and-preserves-the-residual (probe 0))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (ts-lprob-layer-span pos)) (n (+ (ts-vwalk-span pos) 8192)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (pins (nthcdr (ts-lprob-layer-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-layer-span pos) pins prior))
        (n (+ (ts-vwalk-span pos) 8192)) (i (ts-vwalk-span pos))))
   :in-theory (union-theories '(ts-latt-from-score-p ts-vframe-entry-p ts-lprob-suffix-first-pin (:e natp) (:e equal) (:e <))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-latt-suffix-clock-end
 (implies (ts-latt-from-score-p ell pos limit pins prior ram tape)
  (equal (nth (+ (ts-vwalk-span pos) 8192) (nthcdr (ts-lprob-layer-span pos) pins))
          (nth (ts-latt-clock-span pos) pins)))
 :hints (("Goal" :use (ts-latt-clock-geometry)
    :in-theory (union-theories '(acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-+ (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-latt-reference-attention-output (ell pos ram tape)
 (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend ell pos)) (ts-lscale-reference-after ell pos ram tape) (acl2::stories260k-fixed-rom) tape))

(defthmd ts-latt-the-complete-fitted-attention-clock-span-reaches-the-executable-projection-lane
 (let* ((n (ts-latt-clock-span pos)) (out (ts-mp-state-at n pins prior)))
  (implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape)
                (ts-latt-reference-sums-zero-p ram tape) (unsigned-byte-p 6 column))
   (and (ts-pair-source-agrees-p 55 column out (ts-latt-reference-attention-output ell pos ram tape) tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth n pins) out))))
 :hints (("Goal" :use (ts-latt-clock-geometry ts-latt-value-entry-fitted ts-latt-suffix-clock-end ts-lvalue-column
     ts-lprob-the-complete-score-and-probability-prefix-supplies-the-executable-value-inputs
     (:instance ts-latt-reference-sums-zero-p-necc (head (logtail 3 column)))
     (:instance ts-latt-real-score-blocks-retain-the-sum (head (logtail 3 column)))
     (:instance ts-lvalue-at-projection-the-fitted-attention-lane-equals-the-executable-reference
        (pins (nthcdr (ts-lprob-layer-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-layer-span pos) pins prior))
        (ram (ts-lscale-reference-after ell pos ram tape))))
  :in-theory (union-theories '(ts-latt-from-score-p ts-latt-reference-attention-output ts-outwalk-coordinate ts-awalk-point
     ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     (:e ts-outwalk-site) (:e ts-outwalk-age) (:e ts-outwalk-row) (:e ts-outwalk-column) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-latt-value-and-normalization-hold-the-residual
 (implies (and (ts-vframe-entry-p ell pos limit pins prior)
               (ts-lvalue-entry-agrees-p ell pos prior ram tape)
               (ts-nc-live-window-p (+ (ts-vwalk-span pos) 8192) pins prior)
               (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-mp-state-at (+ (ts-vwalk-span pos) 8192) pins prior))
           (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-lvalue-matching-probabilities-and-cached-values-establish-all-physical-normalizer-inputs
       ts-lvalue-domain ts-vns-value-entry ts-vns-span-natural
       ts-vtx-value-clear-and-accumulation-clocks-hold-every-residual-word
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-vwalk-span pos)) (n 8192))
       (:instance ts-vtxn-all-attention-normalization-rows-hold-every-original-residual-word
         (n 64) (row 0) (pins (nthcdr (ts-vwalk-span pos) pins)) (prior (ts-mp-state-at (ts-vwalk-span pos) pins prior))))
  :in-theory (union-theories '(ts-vframe-entry-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      acl2::commutativity-of-+ (:e natp) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-latt-the-complete-fitted-attention-span-keeps-every-original-residual-word
 (implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at (ts-latt-clock-span pos) pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-latt-clock-geometry ts-latt-value-entry-fitted
       ts-lprob-the-complete-score-and-probability-prefix-supplies-the-executable-value-inputs
       ts-lprob-the-complete-score-and-probability-prefix-delivers-the-controller-and-preserves-the-residual
       (:instance ts-latt-value-and-normalization-hold-the-residual
         (pins (nthcdr (ts-lprob-layer-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-layer-span pos) pins prior))
         (ram (ts-lscale-reference-after ell pos ram tape))))
    :in-theory (union-theories '(ts-latt-from-score-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-latt-reference-plan-does-not-write-the-residual
 (and (acl2::s14-plan-does-not-write-bank (nthcdr 5 (acl2::tp-attend ell pos)) :x)
      (acl2::s14-plan-does-not-write-bank (take 3 (nthcdr 2 (acl2::tp-attend ell pos))) :x))
 :hints (("Goal" :in-theory (enable acl2::tp-attend acl2::tp-block acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank)))))

(local (defthmd ts-latt-reference-score-and-attention-preserve-the-residual
 (equal (ts-rmodel-read :x probe (ts-latt-reference-attention-output ell pos ram tape) tape)
        (ts-rmodel-read :x probe ram tape))
 :hints (("Goal" :use (ts-latt-reference-plan-does-not-write-the-residual
   (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
     (acl2::addr (list :x probe)) (acl2::plan (take 3 (nthcdr 2 (acl2::tp-attend ell pos))))
     (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
   (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
     (acl2::addr (list :x probe)) (acl2::plan (nthcdr 5 (acl2::tp-attend ell pos)))
     (acl2::ram (ts-lscale-reference-after ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-rmodel-read ts-latt-reference-attention-output ts-lscale-reference-after
     car-cons cdr-cons (:e car) (:e cdr) (:e member-equal) (:e equal) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-latt-projection-column
 (implies (and (natp j) (< j (ts-pr-columns 55))) (unsigned-byte-p 6 j))
 :hints (("Goal" :in-theory (enable ts-pr-columns unsigned-byte-p integer-range-p natp)))))

(defthmd ts-latt-the-complete-fitted-attention-span-delivers-the-reference-residual-and-the-whole-projection-vector
 (let ((out (ts-mp-state-at (ts-latt-clock-span pos) pins prior))
       (model (ts-latt-reference-attention-output ell pos ram tape)))
 (implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape) (ts-latt-reference-sums-zero-p ram tape)
                (ts-ref-x-ram-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p out model tape) (ts-src-input-vector-agrees-p 55 out model tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth (ts-latt-clock-span pos) pins) out))))
 :hints (("Goal" :use (
    (:instance ts-latt-the-complete-fitted-attention-span-keeps-every-original-residual-word
     (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-latt-clock-span pos) pins prior) (ts-latt-reference-attention-output ell pos ram tape) tape)))
    (:instance ts-latt-reference-score-and-attention-preserve-the-residual
     (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-latt-clock-span pos) pins prior) (ts-latt-reference-attention-output ell pos ram tape) tape)))
    (:instance ts-ref-x-ram-agrees-p-necc
     (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at (ts-latt-clock-span pos) pins prior) (ts-latt-reference-attention-output ell pos ram tape) tape)))
    (:instance ts-latt-the-complete-fitted-attention-clock-span-reaches-the-executable-projection-lane
     (column (ts-src-input-vector-agrees-p-witness 55 (ts-mp-state-at (ts-latt-clock-span pos) pins prior) (ts-latt-reference-attention-output ell pos ram tape) tape)))
    (:instance ts-latt-the-complete-fitted-attention-clock-span-reaches-the-executable-projection-lane (column 0))
    (:instance ts-latt-projection-column
     (j (ts-src-input-vector-agrees-p-witness 55 (ts-mp-state-at (ts-latt-clock-span pos) pins prior) (ts-latt-reference-attention-output ell pos ram tape) tape))))
  :in-theory (union-theories '(ts-src-input-vector-agrees-p ts-ref-x-ram-agrees-p ts-rmodel-read (:e unsigned-byte-p))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
