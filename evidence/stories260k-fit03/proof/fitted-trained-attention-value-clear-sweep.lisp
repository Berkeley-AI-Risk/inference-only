(in-package "SV")
(include-book "fitted-trained-attention-value-clear-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vinit-entry-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit)
      (ts-resreg-state-p (ts-vwalk-point 50 0 0 0 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 512 pins prior)))
(defun ts-vinit-slot (row age) (+ (* 8 row) age))
(local (fgl::def-fgl-thm ts-vinit-low-rank-bits
 (let* ((pc (+ 50 (loghead 1 m)))
        (age (loghead 3 a)) (h (loghead 6 b)) (j (loghead 7 c)) (k (loghead 3 d))
        (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e))
        (r (loghead 6 rr)) (t0 (loghead 3 aa))
        (s (ts-vwalk-point pc age h j k ell pos limit)))
   (implies (and (ts-vwalk-legal pc age h j k ell pos limit)
                 (equal (ts-vwalk-rank s) (ts-vinit-slot r t0)))
      (equal s (ts-vwalk-point 50 t0 r 0 0 ell pos limit)))) :rule-classes nil))
(local (defthmd ts-vinit-geometry-widths
 (implies (ts-vwalk-legal pc age h j k ell pos limit)
  (and (equal (loghead 3 age) age) (equal (loghead 6 h) h) (equal (loghead 7 j) j)
       (equal (loghead 3 k) k) (equal (loghead 3 ell) ell) (equal (loghead 7 pos) pos)
       (equal (loghead 7 limit) limit) (member-equal pc '(50 51))))
 :hints (("Goal" :in-theory (enable ts-vwalk-legal ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthm ts-vinit-unique-clear-point
 (implies (and (ts-vwalk-running-p s ell pos limit) (unsigned-byte-p 6 row) (unsigned-byte-p 3 age)
               (equal (ts-vwalk-rank s) (ts-vinit-slot row age)))
    (equal s (ts-vwalk-point 50 age row 0 0 ell pos limit)))
 :hints (("Goal" :use ((:instance ts-vinit-geometry-widths
          (pc (nth 2 s)) (age (nth 3 s)) (h (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)))
       (:instance ts-vinit-low-rank-bits
          (m (- (nth 2 s) 50)) (a (nth 3 s)) (b (nth 4 s)) (c (nth 5 s)) (d (nth 6 s)) (l ell)
          (p pos) (e limit) (rr row) (aa age)))
   :in-theory (union-theories '(ts-vwalk-running-p acl2::loghead-identity member-equal
     (:e loghead) (:e unary--) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)) :rule-classes nil))
(local (defthmd ts-vinit-start-and-slot-bounds
 (implies (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 6 row) (unsigned-byte-p 3 age))
  (let ((start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (clock (ts-vinit-slot row age)))
   (and (ts-vwalk-running-p start ell pos limit) (equal (ts-vwalk-rank start) 0)
        (natp clock) (< clock 512) (< 512 (ts-vwalk-span pos)))))
 :hints (("Goal" :in-theory (union-theories '(ts-rwalk-domain ts-vinit-slot ts-vwalk-point ts-awalk-point
       ts-vwalk-running-p ts-vwalk-legal ts-vwalk-rank ts-vwalk-time ts-vwalk-span nth natp
       unsigned-byte-p integer-range-p car-cons cdr-cons (:e expt) (:e zp) (:e binary-+) (:e binary-*)
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vinit-zero-left (implies (natp n) (equal (+ 0 n) n))
 :hints (("Goal" :in-theory (enable natp)))))

(defthmd ts-vinit-the-512-clock-clear-visits-exactly-the-64-attention-rows
 (let ((clock (ts-vinit-slot row age)))
 (implies (and (ts-vinit-entry-p ell pos limit pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 3 age))
   (ts-resreg-state-p (ts-vwalk-point 50 age row 0 0 ell pos limit)
        (nth clock pins) (ts-mp-state-at clock pins prior))))
 :hints (("Goal" :use (ts-vinit-start-and-slot-bounds
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 512) (i (ts-vinit-slot row age)))
    (:instance ts-vwalk-each-live-clock-visits-the-required-value-row
      (start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (n (ts-vinit-slot row age)))
    (:instance ts-vinit-unique-clear-point (s (ts-vwalk-at (ts-vinit-slot row age)
                 (ts-vwalk-point 50 0 0 0 0 ell pos limit)))))
   :in-theory (union-theories '(ts-vinit-entry-p ts-vinit-zero-left (:e natp) (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vinit-index-live
 (implies (and (natp i) (natp n) (< i n) (ts-nc-live-window-p n pins prior))
  (and (ts-qn-bits-p (nth i pins))
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :induct (ts-nc-live-window-p n pins prior)
                 :in-theory (union-theories '(ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vinit-fields
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-resreg-state-p (ts-vwalk-point 50 age row 0 0 ell pos limit) pin prior)
          (unsigned-byte-p 6 row) (unsigned-byte-p 3 age) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p 50 age env) (ts-qa-clock-p env)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))
        (implies (equal age 7) (ts-aw-addr-p 50 row 0 0 env)))))
 :hints (("Goal" :in-theory (union-theories '(ts-resreg-state-p ts-vwalk-point ts-awalk-point ts-body-state
     ts-factor-clock-p ts-qa-clock-p ts-ff-frame-aux-p ts-ff-frame-the-sum-operand-reads-only-the-starting-register
     ts-gain-row ts-ard-coordinates-p ts-aw-addr-p ts-aw-coord-p acl2::cons-equal car-cons cdr-cons unsigned-byte-p integer-range-p (:e expt)
     member-equal (:e ts-ard-pcs) (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e ts-aw-slot) (:e ts-aw-site)
     (:e car) (:e cdr) (:e consp) (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vinit-pin-arithmetic
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 3 age))
  (let ((start (* 8 row)))
    (and (natp start) (natp age) (equal (ts-vinit-slot row age) (+ start age)))))
 :hints (("Goal" :in-theory (enable ts-vinit-slot natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vinit-clear-clock
 (let ((start (* 8 row)))
  (implies (and (ts-vinit-entry-p ell pos limit pins prior)
                (unsigned-byte-p 6 row) (unsigned-byte-p 3 age))
     (ts-vclear-clock-p age row 0 (nthcdr start pins) (ts-mp-state-at start pins prior))))
 :hints (("Goal" :use (ts-vinit-pin-arithmetic ts-vinit-start-and-slot-bounds
    ts-vinit-the-512-clock-clear-visits-exactly-the-64-attention-rows
    (:instance ts-vinit-index-live (n 512) (i (ts-vinit-slot row age)))
    (:instance ts-vinit-fields (pin (nth (ts-vinit-slot row age) pins)) (prior (ts-mp-state-at (ts-vinit-slot row age) pins prior))))
   :in-theory (union-theories '(ts-vinit-entry-p ts-vclear-clock-p ts-mp-env-at ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        acl2::nth-of-nthcdr acl2::nfix-when-natp commutativity-of-+ (:e natp) (:e nfix) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vinit-count (n)
 (if (zp n) 0 (1+ (ts-vinit-count (1- n))))))
(local (defthmd ts-vinit-clear-window
 (let ((start (* 8 row)))
  (implies (and (ts-vinit-entry-p ell pos limit pins prior)
                (unsigned-byte-p 6 row) (natp n) (<= n 8))
     (ts-vclear-window n row 0 (nthcdr start pins) (ts-mp-state-at start pins prior))))
 :hints (("Goal" :induct (ts-vinit-count n) :in-theory (union-theories '((:induction ts-vinit-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vinit-clear-clock (age (1- n))))
   :expand ((:free (ps st) (ts-vclear-window n row 0 ps st)))
   :in-theory (union-theories '(natp posp zp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((:free (ps st) (ts-vclear-window 0 row 0 ps st)))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-vinit-each-eight-clock-retirement-clears-only-its-one-attention-word
 (let ((start (* 8 row)))
  (implies (and (ts-vinit-entry-p ell pos limit pins prior)
                (unsigned-byte-p 6 row) (unsigned-byte-p 9 probe))
     (equal (ts-ard-word :att probe (ts-mp-state-at (+ 8 start) pins prior))
            (if (equal row probe) 0 (ts-ard-word :att probe (ts-mp-state-at start pins prior))))))
 :hints (("Goal" :use ((:instance ts-vinit-pin-arithmetic (age 0))
       (:instance ts-vinit-clear-window (n 8))
       (:instance ts-vclear-the-eight-clear-clocks-zero-only-the-addressed-attention-word-and-preserve-all-other-initial-words
         (head row) (col 0) (pins (nthcdr (* 8 row) pins)) (prior (ts-mp-state-at (* 8 row) pins prior))))
   :in-theory (union-theories '(ts-ard-index ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      commutativity-of-+ (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e natp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-vinit-retirement-arithmetic
 (implies (and (posp n) (<= n 64) (unsigned-byte-p 9 probe))
  (and (unsigned-byte-p 6 (1- n)) (natp (1- n)) (<= (1- n) 64)
       (equal (+ 8 (* 8 (1- n))) (* 8 n))
       (equal (< probe n) (or (equal probe (1- n)) (< probe (1- n))))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(defthmd ts-vinit-every-clear-prefix-keeps-all-unvisited-attention-words
 (implies (and (ts-vinit-entry-p ell pos limit pins prior) (natp n) (<= n 64) (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at (* 8 n) pins prior))
         (if (< probe n) 0 (ts-ard-word :att probe prior))))
 :hints (("Goal" :induct (ts-vinit-count n)
   :in-theory (union-theories '((:induction ts-vinit-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-vinit-retirement-arithmetic
    (:instance ts-vinit-each-eight-clock-retirement-clears-only-its-one-attention-word (row (1- n))))
   :in-theory (union-theories '(natp posp zp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp zp unsigned-byte-p integer-range-p (:e expt) (:e binary-*) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-vinit-the-complete-512-clock-clear-initializes-all-64-attention-values
 (implies (and (ts-vinit-entry-p ell pos limit pins prior) (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at 512 pins prior))
         (if (< probe 64) 0 (ts-ard-word :att probe prior))))
 :hints (("Goal" :use ((:instance ts-vinit-every-clear-prefix-keeps-all-unvisited-attention-words (n 64)))
  :in-theory (union-theories '((:e <) (:e natp) (:e binary-*) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-vinit-first-mac-bits
 (let* ((pc (+ 50 (loghead 1 m)))
        (age (loghead 3 a)) (h (loghead 6 b)) (j (loghead 7 c)) (k (loghead 3 d))
        (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e))
        (s (ts-vwalk-point pc age h j k ell pos limit)))
   (implies (and (ts-vwalk-legal pc age h j k ell pos limit) (equal (ts-vwalk-rank s) 512))
      (equal s (ts-vwalk-point 51 0 0 0 0 ell pos limit)))) :rule-classes nil))
(local (defthm ts-vinit-only-first-mac-has-rank-512
 (implies (and (ts-vwalk-running-p s ell pos limit) (equal (ts-vwalk-rank s) 512))
    (equal s (ts-vwalk-point 51 0 0 0 0 ell pos limit)))
 :hints (("Goal" :use ((:instance ts-vinit-geometry-widths
          (pc (nth 2 s)) (age (nth 3 s)) (h (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)))
       (:instance ts-vinit-first-mac-bits
          (m (- (nth 2 s) 50)) (a (nth 3 s)) (b (nth 4 s)) (c (nth 5 s)) (d (nth 6 s)) (l ell)
          (p pos) (e limit)))
   :in-theory (union-theories '(ts-vwalk-running-p acl2::loghead-identity member-equal
     (:e loghead) (:e unary--) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)) :rule-classes nil))
(defthmd ts-vinit-the-512-clock-clear-reaches-the-first-weighted-value-mac
 (implies (ts-vinit-entry-p ell pos limit pins prior)
   (ts-resreg-state-p (ts-vwalk-point 51 0 0 0 0 ell pos limit)
        (nth 512 pins) (ts-mp-state-at 512 pins prior)))
 :hints (("Goal" :use ((:instance ts-vinit-start-and-slot-bounds (row 0) (age 0))
    (:instance ts-vwalk-each-live-clock-visits-the-required-value-row
      (start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (n 512))
    (:instance ts-vinit-only-first-mac-has-rank-512 (s (ts-vwalk-at 512
                 (ts-vwalk-point 50 0 0 0 0 ell pos limit)))))
   :in-theory (union-theories '(ts-vinit-entry-p (:e unsigned-byte-p) (:e natp) (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-vinit-tape-offset
 (implies (ts-pt-origin pos limit pins prior tape)
  (and (ts-rwalk-domain 0 pos limit) (natp (ts-pt-end pos))))
 :hints (("Goal" :in-theory (e/d (ts-pt-origin ts-kwalk-tape-entry-p ts-pt-end ts-gt-end ts-gt-start
    ts-awalk-span ts-scale-span ts-probs-span ts-rwalk-domain natp unsigned-byte-p integer-range-p)
    (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-vinit-the-tape-supplies-the-clearing-entry-and-its-exact-pin-suffix
 (let ((from (ts-pt-end pos)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-nc-live-window-p (+ from 512) pins prior)
       (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
   (ts-vinit-entry-p 0 pos limit (nthcdr from pins) (ts-mp-state-at from pins prior))))
 :hints (("Goal" :use (ts-vinit-tape-offset
    (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
      (head 0) (col 0) (ram nil))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-pt-end pos)) (n 512)))
   :in-theory (union-theories '(ts-vinit-entry-p ts-vinit-zero-left ts-eprob-point ts-vwalk-point ts-rwalk-domain unsigned-byte-p integer-range-p (:e expt)
     acl2::nth-of-nthcdr acl2::nfix-when-natp (:e nfix) (:e natp) (:e <) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vinit-the-trained-tape-reaches-the-weighted-value-loop-with-64-cleared-words
 (let* ((from (ts-pt-end pos)) (end (+ from 512)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-nc-live-window-p end pins prior)
       (ts-atape-prior-keys-p 7 pos 7 pos pins prior) (unsigned-byte-p 9 probe))
   (and (ts-resreg-state-p (ts-vwalk-point 51 0 0 0 0 0 pos limit) (nth end pins) (ts-mp-state-at end pins prior))
        (equal (ts-ard-word :att probe (ts-mp-state-at end pins prior))
         (if (< probe 64) 0 (ts-ard-word :att probe (ts-mp-state-at from pins prior)))))))
 :hints (("Goal" :use (ts-vinit-the-tape-supplies-the-clearing-entry-and-its-exact-pin-suffix ts-vinit-tape-offset
    (:instance ts-vinit-the-512-clock-clear-reaches-the-first-weighted-value-mac
       (ell 0) (pins (nthcdr (ts-pt-end pos) pins)) (prior (ts-mp-state-at (ts-pt-end pos) pins prior)))
    (:instance ts-vinit-the-complete-512-clock-clear-initializes-all-64-attention-values
       (ell 0) (pins (nthcdr (ts-pt-end pos) pins)) (prior (ts-mp-state-at (ts-pt-end pos) pins prior))))
   :in-theory (union-theories '(acl2::nth-of-nthcdr acl2::nfix-when-natp commutativity-of-+
        ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e nfix) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
