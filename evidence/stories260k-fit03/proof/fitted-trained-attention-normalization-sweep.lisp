; Join all weighted-value folds to the exact 8,192-clock normalization
; sweep, including the mapped attention words at the output-projection entry.
(in-package "SV")
(include-book "fitted-trained-attention-normalization-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun ts-vns-input-p (row st)
 (let ((den (ts-ahead-word :sum 40 (logtail 3 row) st)))
  (and (unsigned-byte-p 56 (ts-ard-word :att row st)) (unsigned-byte-p 38 den) (posp den))))
(defun ts-vns-inputs-p (end row st)
 (if (zp end) t
  (and (implies (<= row (1- end)) (ts-vns-input-p (1- end) st))
       (ts-vns-inputs-p (1- end) row st))))
(defun ts-vns-normalized (row st)
 (loghead 56
  (s14-div-result-word (loghead 64 (logext 56 (ts-ard-word :att row st)))
       (ts-ahead-word :sum 40 (logtail 3 row) st))))
(local (defun ts-vns-count (n) (if (zp n) 0 (1+ (ts-vns-count (1- n))))))
(local (defthmd ts-vns-one-input
 (implies (and (natp row) (natp probe) (<= row probe) (< probe end)
               (natp end) (ts-vns-inputs-p end row prior))
   (ts-vns-input-p probe prior))
 :hints (("Goal" :induct (ts-vns-count end)
   :in-theory (union-theories '((:induction ts-vns-count) natp zp ts-vns-inputs-p) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal probe (1- end))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-row-widths
 (implies (and (natp row) (< row 64))
    (and (unsigned-byte-p 6 row) (unsigned-byte-p 9 row) (unsigned-byte-p 4 (logtail 3 row))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp bitops::unsigned-byte-p-of-logtail)))))
(defun ts-vns-entry-p (row ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit) (natp row) (< row 64)
      (ts-resreg-state-p (ts-vnc-coordinate 0 row ell pos limit) (nth 0 pins) prior)
      (ts-vns-inputs-p 64 row prior)))
(local (defthmd ts-vns-first-row-ready
 (implies (ts-vns-entry-p row ell pos limit pins prior)
  (and (ts-vnc-row-entry-p row ell pos limit pins prior) (ts-vns-input-p row prior)))
 :hints (("Goal" :use (ts-vns-row-widths (:instance ts-vns-one-input (end 64) (probe row)))
  :in-theory (union-theories '(ts-vns-entry-p ts-vns-input-p ts-vnc-row-entry-p ts-vnc-domain
        (:e unsigned-byte-p) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-first-row
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 4 head))
  (let ((next (ts-mp-state-at 128 pins prior)))
   (and (equal (ts-ard-word :att probe next)
          (if (equal probe row) (ts-vns-normalized row prior) (ts-ard-word :att probe prior)))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head prior))
        (ts-resreg-state-p (if (< row 63) (ts-vnc-coordinate 0 (1+ row) ell pos limit)
                           (ts-awalk-point 53 0 0 0 0 ell pos limit))
         (nth 128 pins) next))))
 :hints (("Goal" :use (ts-vns-first-row-ready
   ts-vnr-one-live-row-writes-the-original-weighted-average-and-preserves-every-other-attention-word
   ts-vnr-at-retirement-the-controller-advances-to-the-next-row-or-output-projection
   (:instance ts-vnr-all-128-clocks-preserve-the-head-denominators (n 128)))
  :in-theory (union-theories '(ts-vns-input-p ts-vns-normalized (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-first-row-leaves-later-numerators-and-denominators
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (natp probe) (< row probe) (< probe 64))
  (let ((next (ts-mp-state-at 128 pins prior)))
   (and (equal (ts-ard-word :att probe next) (ts-ard-word :att probe prior))
        (equal (ts-ahead-word :sum 40 (logtail 3 probe) next)
               (ts-ahead-word :sum 40 (logtail 3 probe) prior)))))
 :hints (("Goal" :use ((:instance ts-vns-first-row (head (logtail 3 probe)))
    (:instance ts-vns-row-widths (row probe)))
  :in-theory (union-theories '(natp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-next-inputs
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
              (natp end) (<= end 64))
  (ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :induct (ts-vns-count end)
   :in-theory (union-theories '((:induction ts-vns-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vns-first-row-leaves-later-numerators-and-denominators (probe (1- end)))
       (:instance ts-vns-one-input (end 64) (probe (1- end))))
    :expand ((ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
    :in-theory (union-theories '(ts-vns-entry-p ts-vns-input-p natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vns-next-entry
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (< row 63)
               (ts-nc-live-window-p 128 pins prior))
    (ts-vns-entry-p (1+ row) ell pos limit (nthcdr 128 pins) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :use ((:instance ts-vns-first-row (head 0) (probe 0)) (:instance ts-vns-next-inputs (end 64)))
   :in-theory (union-theories '(ts-vns-entry-p acl2::nth-of-nthcdr natp
        (:e unsigned-byte-p) (:e <) (:e zp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vns-induct (n row pins prior)
 (if (zp n) (list row pins prior)
  (ts-vns-induct (1- n) (1+ row) (nthcdr 128 pins) (ts-mp-state-at 128 pins prior)))))
(local (defthmd ts-vns-row-arithmetic
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
  (and (natp (1- n)) (natp (1+ row)) (< row 64) (<= (+ (1+ row) (1- n)) 64)
       (equal (+ (1+ row) (1- n)) (+ row n)) (natp (* 128 n)) (natp (* 128 (1- n)))
       (<= 128 (* 128 n)) (equal (+ 128 (* 128 (1- n))) (* 128 n))
       (implies (< 1 n) (< row 63))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(local (defthmd ts-vns-next-normalized
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (natp probe) (< row probe) (< probe 64))
  (equal (ts-vns-normalized probe (ts-mp-state-at 128 pins prior))
          (ts-vns-normalized probe prior)))
 :hints (("Goal" :use (ts-vns-first-row-leaves-later-numerators-and-denominators)
   :in-theory (union-theories '(ts-vns-normalized) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-probe-natural
 (implies (unsigned-byte-p 9 probe) (natp probe))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-vns-entry-row-is-natural
 (implies (ts-vns-entry-p row ell pos limit pins prior) (and (natp row) (< row 64)))
 :hints (("Goal" :in-theory (union-theories '(ts-vns-entry-p) (theory 'minimal-theory))))))
(local (defthmd ts-vns-clock-arithmetic
 (implies (posp n)
  (and (natp (* 128 n)) (natp (* 128 (1- n))) (<= 128 (* 128 n))
       (equal (+ 128 (* 128 (1- n))) (* 128 n))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(local (defthmd ts-vns-suffix-bridges
 (let ((rest (* 128 (1- n))) (clocks (* 128 n))
       (shifted (nthcdr 128 pins)) (next (ts-mp-state-at 128 pins prior)))
  (implies (and (posp n) (ts-nc-live-window-p clocks pins prior))
    (and (ts-nc-live-window-p 128 pins prior) (ts-nc-live-window-p rest shifted next)
         (equal (ts-mp-state-at rest shifted next) (ts-mp-state-at clocks pins prior))
         (equal (nth rest shifted) (nth clocks pins)))))
 :hints (("Goal" :use (ts-vns-clock-arithmetic
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 128 n)) (i 128))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 128) (n (* 128 (1- n))))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 128) (j (* 128 (1- n)))))
  :in-theory (union-theories '(acl2::commutativity-of-+ acl2::nth-of-nthcdr acl2::nfix-when-natp (:e natp) (:e nfix) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-add-zero-on-the-right
 (implies (integerp x) (equal (+ x 0) x))))

(defthmd ts-vns-normalization-sweep-produces-the-exact-rounded-attention-values-and-reaches-output-projection
 (let* ((clocks (* 128 n)) (end (+ row n)) (st (ts-mp-state-at clocks pins prior)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (<= end 64)
       (ts-nc-live-window-p clocks pins prior) (unsigned-byte-p 9 probe) (unsigned-byte-p 4 head))
   (and (equal (ts-ard-word :att probe st)
        (if (and (<= row probe) (< probe end)) (ts-vns-normalized probe prior) (ts-ard-word :att probe prior)))
      (equal (ts-ahead-word :sum 40 head st) (ts-ahead-word :sum 40 head prior))
      (ts-resreg-state-p (if (< end 64) (ts-vnc-coordinate 0 end ell pos limit)
                           (ts-awalk-point 53 0 0 0 0 ell pos limit))
         (nth clocks pins) st))))
 :hints (("Goal" :induct (ts-vns-induct n row pins prior)
   :in-theory (union-theories '((:induction ts-vns-induct) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal n 1) (equal probe row) (<= probe row) (< probe (+ row n)))
   :use (ts-vns-row-arithmetic ts-vns-entry-row-is-natural ts-vns-next-entry ts-vns-first-row
         ts-vns-next-normalized ts-vns-probe-natural ts-vns-suffix-bridges)
   :in-theory (union-theories '(natp posp zp (:e <) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use ((:instance ts-vns-add-zero-on-the-right (x row)))
   :expand ((:free (ps state) (ts-mp-state-at 0 ps state)))
   :in-theory (union-theories '(ts-vns-entry-p natp zp acl2::unicity-of-0 fix (:e zp) (:e binary-*) (:e binary-+) (:e equal))
      (theory 'minimal-theory)))))

(defun ts-vns-head-ready-p (head prior)
 (let ((d (ts-ahead-word :sum 40 head prior)))
  (and (unsigned-byte-p 38 d) (posp d))))
(defun ts-vns-heads-ready-p (n prior)
 (if (zp n) t (and (ts-vns-head-ready-p (1- n) prior) (ts-vns-heads-ready-p (1- n) prior))))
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
(defun ts-vns-fold-result (row ell pos prior)
 (loghead 56
   (s14-div-result-word (loghead 64 (logext 56 (ts-vdot-fold (1+ pos) (logtail 3 row) (loghead 3 row) ell prior)))
      (ts-ahead-word :sum 40 (logtail 3 row) prior))))
(defthmd ts-vns-value-accumulation-and-8192-normalization-clocks-reach-the-original-weighted-average-vector
 (let* ((start (ts-vwalk-span pos)) (end (+ start 8192)) (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
        (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior)
        (ts-nc-live-window-p end pins prior) (unsigned-byte-p 9 probe))
   (and (equal (ts-ard-word :att probe out)
          (if (< probe 64) (ts-vns-fold-result probe ell pos prior)
             (ts-ard-word :att probe prior)))
        (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 ell pos limit) (nth end pins) out))))
 :hints (("Goal" :use (ts-vns-value-entry ts-vns-span-natural ts-vns-probe-natural
    (:instance ts-vns-value-numerator-and-head-sum (row probe))
    (:instance ts-vdot-at-normalization-entry-every-weighted-value-fold-matches-the-fitted-attention-ram)
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-vwalk-span pos)) (n 8192))
    (:instance ts-vns-normalization-sweep-produces-the-exact-rounded-attention-values-and-reaches-output-projection
       (row 0) (n 64) (head 0) (pins (nthcdr (ts-vwalk-span pos) pins))
       (prior (ts-mp-state-at (ts-vwalk-span pos) pins prior))))
  :in-theory (union-theories '(ts-vframe-entry-p ts-vns-fold-result ts-vns-normalized natp
     ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr acl2::nfix-when-natp
     acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e unsigned-byte-p) (:e natp) (:e nfix) (:e <) (:e binary-+) (:e binary-*) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
