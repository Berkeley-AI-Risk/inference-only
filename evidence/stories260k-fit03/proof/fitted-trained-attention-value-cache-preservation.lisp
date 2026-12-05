; The score scaling, maximum, and probability instructions leave the
; original fitted value cache available at the weighted-value sweep entry.
(in-package "SV")
(include-book "fitted-trained-first-layer-attention-to-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vtk-scale-entry-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit)
      (ts-resreg-state-p (ts-scale-point 44 0 0 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-scale-span pos) pins prior)))
(local (defthmd ts-vtk-cursor-pc
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
       (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vtk-scale-start
 (let ((s (ts-scale-point 44 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-scale-running-p s ell pos limit) (equal (ts-scale-at-time s) 0) (natp (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-scale-running-p ts-scale-p ts-scale-point ts-awalk-point
     ts-scale-at-time ts-scale-time ts-scale-before ts-scale-span ts-rwalk-domain natp unsigned-byte-p integer-range-p)
     (ts-resreg-state-p))))))
(local (defthmd ts-vtk-scale-pc-is-away-from-value-cache-writes
 (implies (and (ts-vtk-scale-entry-p ell pos limit pins prior) (natp i) (< i (ts-scale-span pos)))
    (ts-kpage-away-p t (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-vtk-scale-start
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-span pos)))
   (:instance ts-scale-every-live-clock-visits-the-required-head-position-and-instruction
      (start (ts-scale-point 44 0 0 0 ell pos limit)) (n i))
   (:instance ts-vtk-cursor-pc (env (ts-mp-env-at i pins prior))))
  :in-theory (union-theories '(ts-vtk-scale-entry-p ts-scale-running-p ts-scale-p ts-resreg-state-p
    ts-mp-env-at ts-kpage-away-p natp acl2::unicity-of-0 fix member-equal car-cons cdr-cons
    (:e unsigned-byte-p) (:e <) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vtk-count (n) (if (zp n) 0 (1+ (ts-vtk-count (1- n))))))
(local (defthmd ts-vtk-scale-preserves-the-value-page
 (implies (and (ts-vtk-scale-entry-p ell pos limit pins prior) (natp n) (<= n (ts-scale-span pos)))
   (ts-kpage-span-p t n pins prior))
 :hints (("Goal" :induct (ts-vtk-count n)
   :in-theory (union-theories '((:induction ts-vtk-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-vtk-scale-start
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-span pos)) (i n))
     (:instance ts-vtk-scale-pc-is-away-from-value-cache-writes (i (1- n))))
    :expand ((ts-kpage-span-p t n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-vtk-scale-entry-p ts-mp-env-at natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-kpage-span-p t 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtk-score-scaling-and-maximum-selection-retain-every-original-value-cache-word
 (implies (and (ts-vtk-scale-entry-p ell pos limit pins prior) (natp n) (<= n (ts-scale-span pos)))
  (equal (ts-kbus-original t head col inner ell (ts-mp-state-at n pins prior))
         (ts-kbus-original t head col inner ell prior)))
 :hints (("Goal" :use (
   ts-vtk-scale-preserves-the-value-page
   (:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction (v t)))
 :in-theory (union-theories '((:e booleanp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vtk-cell-lookup-entry
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior))
 (ts-elu-start-p head col ell pos limit (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use (ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
   ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 8)))
 :in-theory (union-theories '(ts-elu-start-p ts-esub-entry ts-mp-env-at acl2::nth-of-nthcdr acl2::nfix-when-natp
   ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state bitops::unsigned-byte-p-of-loghead ts-esub-original ts-gap-word
   (:e equal) (:e natp) (:e nfix) (:e binary-+)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-cell-clock-bounds
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp age) (< age 8))
  (and (unsigned-byte-p 7 age) (unsigned-byte-p 10 head) (<= age 8)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vtk-cell-exponential-clock
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-elu-live-p age head col ell pos limit pin prior) (natp age) (< age 8)
               (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 48 age env) (ts-qa-clock-p env))))
 :hints (("Goal" :use ts-vtk-cell-clock-bounds
  :in-theory (union-theories '(ts-elu-live-p ts-elu-slot ts-eprob-point ts-awalk-point ts-body-state ts-factor-clock-p ts-qa-clock-p
   ts-gain-row acl2::cons-equal car-cons cdr-cons (:e unsigned-byte-p) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-cell-pin-shift
 (implies (and (natp i) (<= 8 i)) (equal (nth (- i 8) (nthcdr 8 pins)) (nth i pins)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))
(local (defthmd ts-vtk-cell-state-shift
 (implies (and (natp i) (<= 8 i)) (equal (ts-mp-state-at (- i 8) (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)) (ts-mp-state-at i pins prior)))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (j (- i 8)) (k 8)))
 :in-theory (e/d (natp) (ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-mp-state-at nthcdr)) :do-not-induct t))))
(local (defthmd ts-vtk-cell-second-instruction
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
        (natp i) (<= 8 i) (< i 16))
   (and (ts-factor-clock-p 48 (- i 8) env) (ts-qa-clock-p env) (ts-qn-bits-p (nth i pins)))))
 :hints (("Goal" :use (ts-vtk-cell-lookup-entry ts-vtk-cell-pin-shift ts-vtk-cell-state-shift
    (:instance ts-vtk-cell-exponential-clock (age (- i 8)) (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)))
    (:instance ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry
       (n (- i 8)) (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 16)))
  :in-theory (union-theories '(ts-esub-entry ts-mp-env-at natp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtk-shift16
 (and (equal (nth 0 (nthcdr 16 pins)) (nth 16 pins))
      (equal (ts-mp-state-at 8 (nthcdr 16 pins) (ts-mp-state-at 16 pins prior)) (ts-mp-state-at 24 pins prior)))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
   (:e natp) (:e binary-+) (:e nfix) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vtk-sum-entry
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
  (ts-padd-entry head col ell pos limit (nthcdr 16 pins) (ts-mp-state-at 16 pins prior)))
 :hints (("Goal" :use (ts-vtk-shift16 ts-elu-at-sixteen-clocks-the-original-score-difference-has-reached-the-trained-lookup-result
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 16) (n 8)))
 :in-theory (union-theories '(ts-padd-entry ts-prob-cell-entry ts-esub-entry (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-shifted-sum-clock
 (implies (and (natp i) (<= 16 i))
  (and (natp (- i 16)) (equal (+ 16 (- i 16)) i)
       (equal (nth (- i 16) (nthcdr 16 pins)) (nth i pins))))
 :hints (("Goal" :in-theory (e/d (natp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-vtk-cell-quiet-pc
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
                 (natp i) (< i 24))
    (and (ts-qn-bits-p (nth i pins))
         (ts-kpage-away-p t (svex-eval (ts-launch-observe :pc) env)))))
 :hints (("Goal" :cases ((< i 8) (< i 16))
 :use (ts-vtk-sum-entry ts-vtk-shifted-sum-clock
       (:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts)
       (:instance ts-vtk-cell-second-instruction)
       (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
         (i (- i 16)) (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior)))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 16) (j (- i 16))))
 :in-theory (union-theories '(ts-prob-cell-entry ts-kpage-away-p ts-factor-clock-p natp
      (:e unsigned-byte-p) (:e <) (:e natp) (:e equal))
   (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-cell-preserves-the-value-page
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
              (natp n) (<= n 24))
   (ts-kpage-span-p t n pins prior))
 :hints (("Goal" :induct (ts-vtk-count n)
   :in-theory (union-theories '((:induction ts-vtk-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vtk-cell-quiet-pc (i (1- n))))
    :expand ((ts-kpage-span-p t n pins prior))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-kpage-span-p t 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-vtk-all-24-clocks-of-a-probability-cell-preserve-every-value-cache-word
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
  (equal (ts-kbus-original t h j x ell (ts-mp-state-at 24 pins prior))
         (ts-kbus-original t h j x ell prior)))
 :hints (("Goal" :use ((:instance ts-vtk-cell-preserves-the-value-page (n 24))
   (:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
     (v t) (n 24) (head h) (col j) (inner x)))
 :in-theory (union-theories '((:e booleanp) (:e natp) (:e <)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vtk-probs-score-at
 (implies (and (ts-probs-score-rows-p n st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ard-word :score probe st) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-probs-score-rows-p n st prior)
  :in-theory (union-theories '(natp zp ts-probs-score-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (defthmd ts-vtk-probs-max-at
 (implies (and (ts-probs-head-rows-p n rank pos st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ahead-word :max 48 probe st) (ts-ahead-word :max 48 probe prior)))
 :hints (("Goal" :induct (ts-probs-head-rows-p n rank pos st prior)
  :in-theory (union-theories '(natp zp ts-probs-head-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-vtk-probs-order-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
  (implies (ts-cell-coordinates-p head col ell pos limit) (ts-probs-order head col ell pos limit))) :rule-classes nil))
(local (defthmd ts-vtk-probs-order-holds
 (implies (ts-cell-coordinates-p head col ell pos limit) (ts-probs-order head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-vtk-probs-order-bits (h head) (c col) (p pos) (l ell) (e limit)))
   :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-vtk-probs-window-size
 (implies (ts-probs-loop-p ell pos limit pins prior) (natp (ts-probs-span pos)))
 :hints (("Goal" :in-theory (e/d (ts-probs-loop-p ts-probs-span ts-rwalk-domain unsigned-byte-p integer-range-p)
                              (ts-nc-live-window-p ts-resreg-state-p ts-eprob-point))))))
(local (defthmd ts-vtk-probs-plus-zero (implies (natp k) (and (equal (+ 0 k) k) (equal (+ k 0) k)))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vtk-probs-offset24
 (implies (natp k) (and (natp (+ k 24)) (<= k (+ k 24))))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vtk-probs-entry-shift
 (let ((k (ts-probs-time head col pos)))
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-probs-prefix head col ell pos limit pins prior))
    (ts-prob-cell-entry head col ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use (ts-vtk-probs-order-holds ts-vtk-probs-window-size (:instance ts-vtk-probs-offset24 (k (ts-probs-time head col pos)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-probs-span pos)) (i (+ (ts-probs-time head col pos) 24)))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-probs-time head col pos)) (n 24))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 8) (pins (nthcdr (ts-probs-time head col pos) pins)) (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior))))
 :in-theory (union-theories '(ts-prob-cell-entry ts-esub-entry ts-probs-loop-p ts-probs-order ts-probs-prefix
  acl2::nth-of-nthcdr acl2::nfix-when-natp ts-vtk-probs-plus-zero (:e natp) (:e nfix) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtk-probs-shift-clock
 (implies (natp k) (and (equal (nth 24 (nthcdr k pins)) (nth (+ k 24) pins))
  (equal (ts-mp-state-at 24 (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k 24) pins prior))))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr acl2::nfix-when-natp ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
  commutativity-of-+ (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-vtk-probs-end-observers-bits
 (let ((pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)) (probe (loghead 10 a)) (head-probe (loghead 4 b)))
   (implies (ts-rwalk-domain ell pos limit) (ts-probs-end-observers ell pos limit probe head-probe))) :rule-classes nil))
(local (defthmd ts-vtk-probs-end-observers-holds
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head-probe))
  (ts-probs-end-observers ell pos limit probe head-probe))
 :hints (("Goal" :use ((:instance ts-vtk-probs-end-observers-bits (p pos) (l ell) (e limit) (a probe) (b head-probe)))
 :in-theory (union-theories '(ts-probs-loop-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-vtk-probs-offsets
 (implies (ts-cell-coordinates-p head col ell pos limit)
    (and (natp head) (< head 16) (natp (logapp 7 col head)) (< (logapp 7 col head) 1024)))
 :hints (("Goal" :in-theory (e/d (ts-cell-coordinates-p unsigned-byte-p integer-range-p natp logapp) (ts-rwalk-domain))))))
(local (defthmd ts-vtk-probs-cell-inputs
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
            (ts-probs-all-rows-p (ts-grid-rank head col pos) pos st prior))
   (ts-hmax-inputs head col st))
 :hints (("Goal" :use (ts-vtk-probs-offsets
   (:instance ts-vtk-probs-score-at (n 1024) (probe (logapp 7 col head)))
   (:instance ts-vtk-probs-max-at (n 16) (rank (ts-grid-rank head col pos)) (probe head)))
  :in-theory (union-theories '(ts-probs-inputs ts-probs-all-rows-p ts-hmax-inputs (:e natp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-probs-one-cell
 (let* ((k (ts-probs-time head col pos)) (now (ts-mp-state-at k pins prior)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
         (ts-probs-inputs head col prior) (ts-probs-prefix head col ell pos limit pins prior))
    (equal (ts-kbus-original t h j x ell (ts-mp-state-at (+ k 24) pins prior))
           (ts-kbus-original t h j x ell now))))
 :hints (("Goal" :use (ts-vtk-probs-entry-shift ts-vtk-probs-order-holds
       (:instance ts-vtk-probs-shift-clock (k (ts-probs-time head col pos)))
       (:instance ts-vtk-probs-cell-inputs (st (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
       (:instance ts-vtk-all-24-clocks-of-a-probability-cell-preserve-every-value-cache-word
         (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior))
         (pins (nthcdr (ts-probs-time head col pos) pins))))
  :in-theory (union-theories '(ts-probs-prefix ts-probs-order) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtk-probs-first-cell
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-aclr-first head col) (ts-probs-inputs head col prior))
   (equal (ts-kbus-original t h j x ell (ts-mp-state-at (+ (ts-probs-time head col pos) 24) pins prior))
          (ts-kbus-original t h j x ell prior)))
 :hints (("Goal" :use (ts-vtk-probs-window-size ts-vtk-probs-order-holds
       ts-vtk-all-24-clocks-of-a-probability-cell-preserve-every-value-cache-word
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-probs-span pos)) (i 8))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-probs-span pos)) (i 24)))
  :in-theory (union-theories '(ts-probs-order ts-probs-loop-p ts-probs-inputs ts-prob-cell-entry ts-esub-entry
    (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-probs-next-prefix
 (let ((prev-head (ts-aclr-prev-head head col)) (prev-col (ts-aclr-prev-col col pos)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
       (not (ts-aclr-first head col)) (ts-probs-inputs-through prev-head prev-col pos prior))
   (ts-probs-prefix head col ell pos limit pins prior)))
 :hints (("Goal" :use (ts-vtk-probs-order-holds
       (:instance ts-probs-after-every-causal-score-the-probability-matrix-and-sums-agree-with-the-entry-scores
           (head (ts-aclr-prev-head head col)) (col (ts-aclr-prev-col col pos))))
  :in-theory (union-theories '(ts-probs-prefix ts-probs-order ts-probs-end-of-cell) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtk-probs-one-cell-to-original
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
       (ts-probs-inputs-through head col pos prior))
    (equal (ts-kbus-original t h j x ell (ts-mp-state-at (+ (ts-probs-time head col pos) 24) pins prior))
           (ts-kbus-original t h j x ell prior)))
 :hints (("Goal" :induct (ts-probs-inputs-through head col pos prior)
    :in-theory (union-theories '((:induction ts-probs-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :use ts-vtk-probs-first-cell
    :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-vtk-probs-order-holds ts-vtk-probs-next-prefix ts-vtk-probs-one-cell)
    :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (union-theories '(ts-probs-order) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/4" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/5" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/6" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/7" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory)))))
(defthmd ts-vtk-the-probability-sweep-retains-every-original-value-cache-word
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior))
   (equal (ts-kbus-original t h j x ell (ts-mp-state-at (ts-probs-span pos) pins prior))
          (ts-kbus-original t h j x ell prior)))
 :hints (("Goal" :use ((:instance ts-vtk-probs-end-observers-holds (probe 0) (head-probe 0))
     (:instance ts-vtk-probs-one-cell-to-original (head 7) (col pos)))
  :in-theory (union-theories '(ts-probs-end-observers (:e unsigned-byte-p)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
