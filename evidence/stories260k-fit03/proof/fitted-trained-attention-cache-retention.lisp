; The fitted score, probability, value and normalization loops preserve both caches.
(in-package "SV")
(include-book "fitted-trained-layer-cache-retention-before-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))


(local (defthmd ts-kframe-body-pc
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
  (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal))
  (theory 'minimal-theory))))))



(local (defun ts-vtx-count (n) (if (zp n) 0 (1+ (ts-vtx-count (1- n))))))

(local (defthmd ts-kframe-scale-start
 (let ((s (ts-scale-point 44 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-scale-running-p s ell pos limit) (equal (ts-scale-at-time s) 0) (natp (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-scale-running-p ts-scale-p ts-scale-point ts-awalk-point
     ts-scale-at-time ts-scale-time ts-scale-before ts-scale-span ts-rwalk-domain natp unsigned-byte-p integer-range-p)
     (ts-resreg-state-p))))))

(local (defthmd ts-kframe-scaling-range
 (implies (ts-vtk-scale-entry-p ell pos limit pins prior)
   (ts-kframe-interval-p 40 52 (ts-scale-span pos) pins prior))
 :hints (("Goal" :use (ts-kframe-scale-start
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-span pos))
       (i (ts-kframe-interval-p-witness 40 52 (ts-scale-span pos) pins prior)))
   (:instance ts-scale-every-live-clock-visits-the-required-head-position-and-instruction
      (start (ts-scale-point 44 0 0 0 ell pos limit))
      (n (ts-kframe-interval-p-witness 40 52 (ts-scale-span pos) pins prior)))
   (:instance ts-kframe-body-pc
      (env (ts-mp-env-at (ts-kframe-interval-p-witness 40 52 (ts-scale-span pos) pins prior) pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-vtk-scale-entry-p ts-scale-running-p ts-scale-p ts-resreg-state-p
    ts-mp-env-at natp acl2::unicity-of-0 fix member-equal car-cons cdr-cons
    (:e unsigned-byte-p) (:e <) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-score-scaling-and-head-maximum-clocks-hold-every-cache-word
 (implies (and (ts-vtk-scale-entry-p layer pos limit pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at (ts-scale-span pos) pins prior)) (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-scaling-range (ell layer)) (:instance ts-kframe-scale-start (ell layer))
    (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word (lo 40) (hi 52) (n (ts-scale-span pos))))
  :in-theory (union-theories '(ts-vtk-scale-entry-p (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vtxp-cell-lookup-entry
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior))
 (ts-elu-start-p head col ell pos limit (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use (ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
   ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 8)))
 :in-theory (union-theories '(ts-elu-start-p ts-esub-entry ts-mp-env-at acl2::nth-of-nthcdr acl2::nfix-when-natp
   ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state bitops::unsigned-byte-p-of-loghead ts-esub-original ts-gap-word
   (:e equal) (:e natp) (:e nfix) (:e binary-+)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-cell-clock-bounds
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp age) (< age 8))
  (and (unsigned-byte-p 7 age) (unsigned-byte-p 10 head) (<= age 8)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p natp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-vtxp-cell-exponential-clock
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-elu-live-p age head col ell pos limit pin prior) (natp age) (< age 8)
               (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 48 age env) (ts-qa-clock-p env))))
 :hints (("Goal" :use ts-vtxp-cell-clock-bounds
  :in-theory (union-theories '(ts-elu-live-p ts-elu-slot ts-eprob-point ts-awalk-point ts-body-state ts-factor-clock-p ts-qa-clock-p
   ts-gain-row acl2::cons-equal car-cons cdr-cons (:e unsigned-byte-p) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-cell-pin-shift
 (implies (and (natp i) (<= 8 i)) (equal (nth (- i 8) (nthcdr 8 pins)) (nth i pins)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))

(local (defthmd ts-vtxp-cell-state-shift
 (implies (and (natp i) (<= 8 i)) (equal (ts-mp-state-at (- i 8) (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)) (ts-mp-state-at i pins prior)))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (j (- i 8)) (k 8)))
 :in-theory (e/d (natp) (ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-mp-state-at nthcdr)) :do-not-induct t))))

(local (defthmd ts-vtxp-cell-second-instruction
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
        (natp i) (<= 8 i) (< i 16))
   (and (ts-factor-clock-p 48 (- i 8) env) (ts-qa-clock-p env) (ts-qn-bits-p (nth i pins)))))
 :hints (("Goal" :use (ts-vtxp-cell-lookup-entry ts-vtxp-cell-pin-shift ts-vtxp-cell-state-shift
    (:instance ts-vtxp-cell-exponential-clock (age (- i 8)) (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)))
    (:instance ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry
       (n (- i 8)) (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 16)))
  :in-theory (union-theories '(ts-esub-entry ts-mp-env-at natp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-shift16
 (and (equal (nth 0 (nthcdr 16 pins)) (nth 16 pins))
      (equal (ts-mp-state-at 8 (nthcdr 16 pins) (ts-mp-state-at 16 pins prior)) (ts-mp-state-at 24 pins prior)))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
   (:e natp) (:e binary-+) (:e nfix) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-vtxp-sum-entry
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
  (ts-padd-entry head col ell pos limit (nthcdr 16 pins) (ts-mp-state-at 16 pins prior)))
 :hints (("Goal" :use (ts-vtxp-shift16 ts-elu-at-sixteen-clocks-the-original-score-difference-has-reached-the-trained-lookup-result
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 16) (n 8)))
 :in-theory (union-theories '(ts-padd-entry ts-prob-cell-entry ts-esub-entry (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-shifted-sum-clock
 (implies (and (natp i) (<= 16 i))
  (and (natp (- i 16)) (equal (+ 16 (- i 16)) i)
       (equal (nth (- i 16) (nthcdr 16 pins)) (nth i pins))))
 :hints (("Goal" :in-theory (e/d (natp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-kframe-prob-cell-away-from-copy
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
                 (natp i) (< i 24))
    (and (ts-qn-bits-p (nth i pins))
         (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) env)))))
 :hints (("Goal" :cases ((< i 8) (< i 16))
 :use (ts-vtxp-sum-entry ts-vtxp-shifted-sum-clock
       (:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts)
       (:instance ts-vtxp-cell-second-instruction)
       (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
         (i (- i 16)) (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior)))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 16) (j (- i 16))))
 :in-theory (union-theories '(ts-prob-cell-entry ts-kpage-away-p ts-factor-clock-p natp (:e member-equal)
      (:e unsigned-byte-p) (:e <) (:e natp) (:e equal))
   (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-prob-cell-has-no-cache-write
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
              (natp n) (<= n 24))
   (ts-kpage-span-p v n pins prior))
 :hints (("Goal" :induct (ts-vtx-count n)
   :in-theory (union-theories '((:induction ts-vtx-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-kframe-prob-cell-away-from-copy (i (1- n))))
    :expand ((ts-kpage-span-p v n pins prior))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-kpage-span-p v 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(defthmd ts-kframe-all-24-probability-cell-clocks-hold-every-cache-word
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (booleanp v))
  (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 24 pins prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-kframe-prob-cell-has-no-cache-write (n 24))
   (:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction (n 24) (ell cache-layer) (head cache-head) (col cache-col) (inner cache-inner)))
 :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vtxp-probs-score-at
 (implies (and (ts-probs-score-rows-p n st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ard-word :score probe st) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-probs-score-rows-p n st prior)
  :in-theory (union-theories '(natp zp ts-probs-score-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))

(local (defthmd ts-vtxp-probs-max-at
 (implies (and (ts-probs-head-rows-p n rank pos st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ahead-word :max 48 probe st) (ts-ahead-word :max 48 probe prior)))
 :hints (("Goal" :induct (ts-probs-head-rows-p n rank pos st prior)
  :in-theory (union-theories '(natp zp ts-probs-head-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-vtxp-probs-order-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
  (implies (ts-cell-coordinates-p head col ell pos limit) (ts-probs-order head col ell pos limit))) :rule-classes nil))

(local (defthmd ts-vtxp-probs-order-holds
 (implies (ts-cell-coordinates-p head col ell pos limit) (ts-probs-order head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-vtxp-probs-order-bits (h head) (c col) (p pos) (l ell) (e limit)))
   :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-vtxp-probs-window-size
 (implies (ts-probs-loop-p ell pos limit pins prior) (natp (ts-probs-span pos)))
 :hints (("Goal" :in-theory (e/d (ts-probs-loop-p ts-probs-span ts-rwalk-domain unsigned-byte-p integer-range-p)
                              (ts-nc-live-window-p ts-resreg-state-p ts-eprob-point))))))

(local (defthmd ts-vtxp-probs-plus-zero (implies (natp k) (and (equal (+ 0 k) k) (equal (+ k 0) k)))
 :hints (("Goal" :in-theory (enable natp)))))

(local (defthmd ts-vtxp-probs-offset24
 (implies (natp k) (and (natp (+ k 24)) (<= k (+ k 24))))
 :hints (("Goal" :in-theory (enable natp)))))

(local (defthmd ts-vtxp-probs-entry-shift
 (let ((k (ts-probs-time head col pos)))
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-probs-prefix head col ell pos limit pins prior))
    (ts-prob-cell-entry head col ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use (ts-vtxp-probs-order-holds ts-vtxp-probs-window-size (:instance ts-vtxp-probs-offset24 (k (ts-probs-time head col pos)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-probs-span pos)) (i (+ (ts-probs-time head col pos) 24)))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-probs-time head col pos)) (n 24))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 8) (pins (nthcdr (ts-probs-time head col pos) pins)) (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior))))
 :in-theory (union-theories '(ts-prob-cell-entry ts-esub-entry ts-probs-loop-p ts-probs-order ts-probs-prefix
  acl2::nth-of-nthcdr acl2::nfix-when-natp ts-vtxp-probs-plus-zero (:e natp) (:e nfix) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-probs-shift-clock
 (implies (natp k) (and (equal (nth 24 (nthcdr k pins)) (nth (+ k 24) pins))
  (equal (ts-mp-state-at 24 (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k 24) pins prior))))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr acl2::nfix-when-natp ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
  commutativity-of-+ (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm ts-vtxp-probs-end-observers-bits
 (let ((pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)) (probe (loghead 10 a)) (head-probe (loghead 4 b)))
   (implies (ts-rwalk-domain ell pos limit) (ts-probs-end-observers ell pos limit probe head-probe))) :rule-classes nil))

(local (defthmd ts-vtxp-probs-end-observers-holds
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head-probe))
  (ts-probs-end-observers ell pos limit probe head-probe))
 :hints (("Goal" :use ((:instance ts-vtxp-probs-end-observers-bits (p pos) (l ell) (e limit) (a probe) (b head-probe)))
 :in-theory (union-theories '(ts-probs-loop-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-vtxp-probs-offsets
 (implies (ts-cell-coordinates-p head col ell pos limit)
    (and (natp head) (< head 16) (natp (logapp 7 col head)) (< (logapp 7 col head) 1024)))
 :hints (("Goal" :in-theory (e/d (ts-cell-coordinates-p unsigned-byte-p integer-range-p natp logapp) (ts-rwalk-domain))))))

(local (defthmd ts-vtxp-probs-cell-inputs
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
            (ts-probs-all-rows-p (ts-grid-rank head col pos) pos st prior))
   (ts-hmax-inputs head col st))
 :hints (("Goal" :use (ts-vtxp-probs-offsets
   (:instance ts-vtxp-probs-score-at (n 1024) (probe (logapp 7 col head)))
   (:instance ts-vtxp-probs-max-at (n 16) (rank (ts-grid-rank head col pos)) (probe head)))
  :in-theory (union-theories '(ts-probs-inputs ts-probs-all-rows-p ts-hmax-inputs (:e natp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-probs-one-cell
 (let* ((k (ts-probs-time head col pos)) (now (ts-mp-state-at k pins prior)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
         (ts-probs-inputs head col prior) (ts-probs-prefix head col ell pos limit pins prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at (+ k 24) pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer now))))
 :hints (("Goal" :use (ts-vtxp-probs-entry-shift ts-vtxp-probs-order-holds
       (:instance ts-vtxp-probs-shift-clock (k (ts-probs-time head col pos)))
       (:instance ts-vtxp-probs-cell-inputs (st (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
       (:instance ts-kframe-all-24-probability-cell-clocks-hold-every-cache-word
         (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior))
         (pins (nthcdr (ts-probs-time head col pos) pins))))
  :in-theory (union-theories '(ts-probs-prefix ts-probs-order) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-probs-first-cell
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-aclr-first head col) (ts-probs-inputs head col prior) (booleanp v))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at (+ (ts-probs-time head col pos) 24) pins prior))
          (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use (ts-vtxp-probs-window-size ts-vtxp-probs-order-holds
       ts-kframe-all-24-probability-cell-clocks-hold-every-cache-word
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-probs-span pos)) (i 8))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-probs-span pos)) (i 24)))
  :in-theory (union-theories '(ts-probs-order ts-probs-loop-p ts-probs-inputs ts-prob-cell-entry ts-esub-entry
    (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-probs-next-prefix
 (let ((prev-head (ts-aclr-prev-head head col)) (prev-col (ts-aclr-prev-col col pos)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
       (not (ts-aclr-first head col)) (ts-probs-inputs-through prev-head prev-col pos prior))
   (ts-probs-prefix head col ell pos limit pins prior)))
 :hints (("Goal" :use (ts-vtxp-probs-order-holds
       (:instance ts-probs-after-every-causal-score-the-probability-matrix-and-sums-agree-with-the-entry-scores
           (head (ts-aclr-prev-head head col)) (col (ts-aclr-prev-col col pos))))
  :in-theory (union-theories '(ts-probs-prefix ts-probs-order ts-probs-end-of-cell) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-probs-one-cell-to-original
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
       (ts-probs-inputs-through head col pos prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at (+ (ts-probs-time head col pos) 24) pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-probs-inputs-through head col pos prior)
    :in-theory (union-theories '((:induction ts-probs-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :use ts-kframe-probs-first-cell
    :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-vtxp-probs-order-holds ts-vtxp-probs-next-prefix ts-kframe-probs-one-cell)
    :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (union-theories '(ts-probs-order) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/4" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/5" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/6" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/7" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory)))))

(defthmd ts-kframe-the-probability-sweep-preserves-every-cache-word
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior) (booleanp v))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at (ts-probs-span pos) pins prior))
          (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-vtxp-probs-end-observers-holds (probe 0) (head-probe 0))
     (:instance ts-kframe-probs-one-cell-to-original (head 7) (col pos)))
  :in-theory (union-theories '(ts-probs-end-observers (:e unsigned-byte-p)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-vtxn-count (n) (if (zp n) 0 (1+ (ts-vtxn-count (1- n))))))

(local (defthmd ts-vtxn-one-input
 (implies (and (natp row) (natp probe) (<= row probe) (< probe end)
               (natp end) (ts-vns-inputs-p end row prior))
   (ts-vns-input-p probe prior))
 :hints (("Goal" :induct (ts-vtxn-count end)
   :in-theory (union-theories '((:induction ts-vtxn-count) natp zp ts-vns-inputs-p) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal probe (1- end))) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxn-row-widths
 (implies (and (natp row) (< row 64))
    (and (unsigned-byte-p 6 row) (unsigned-byte-p 9 row) (unsigned-byte-p 4 (logtail 3 row))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp bitops::unsigned-byte-p-of-logtail)))))

(local (defthmd ts-vtxn-first-row-ready
 (implies (ts-vns-entry-p row ell pos limit pins prior)
  (and (ts-vnc-row-entry-p row ell pos limit pins prior) (ts-vns-input-p row prior)))
 :hints (("Goal" :use (ts-vtxn-row-widths (:instance ts-vtxn-one-input (end 64) (probe row)))
  :in-theory (union-theories '(ts-vns-entry-p ts-vns-input-p ts-vnc-row-entry-p ts-vnc-domain
        (:e unsigned-byte-p) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxn-first-row
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 4 head))
  (let ((next (ts-mp-state-at 128 pins prior)))
   (and (equal (ts-ard-word :att probe next)
          (if (equal probe row) (ts-vns-normalized row prior) (ts-ard-word :att probe prior)))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head prior))
        (ts-resreg-state-p (if (< row 63) (ts-vnc-coordinate 0 (1+ row) ell pos limit)
                           (ts-awalk-point 53 0 0 0 0 ell pos limit))
         (nth 128 pins) next))))
 :hints (("Goal" :use (ts-vtxn-first-row-ready
   ts-vnr-one-live-row-writes-the-original-weighted-average-and-preserves-every-other-attention-word
   ts-vnr-at-retirement-the-controller-advances-to-the-next-row-or-output-projection
   (:instance ts-vnr-all-128-clocks-preserve-the-head-denominators (n 128)))
  :in-theory (union-theories '(ts-vns-input-p ts-vns-normalized (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxn-first-row-leaves-later-numerators-and-denominators
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (natp probe) (< row probe) (< probe 64))
  (let ((next (ts-mp-state-at 128 pins prior)))
   (and (equal (ts-ard-word :att probe next) (ts-ard-word :att probe prior))
        (equal (ts-ahead-word :sum 40 (logtail 3 probe) next)
               (ts-ahead-word :sum 40 (logtail 3 probe) prior)))))
 :hints (("Goal" :use ((:instance ts-vtxn-first-row (head (logtail 3 probe)))
    (:instance ts-vtxn-row-widths (row probe)))
  :in-theory (union-theories '(natp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxn-next-inputs
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
              (natp end) (<= end 64))
  (ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :induct (ts-vtxn-count end)
   :in-theory (union-theories '((:induction ts-vtxn-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vtxn-first-row-leaves-later-numerators-and-denominators (probe (1- end)))
       (:instance ts-vtxn-one-input (end 64) (probe (1- end))))
    :expand ((ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
    :in-theory (union-theories '(ts-vns-entry-p ts-vns-input-p natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxn-next-entry
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (< row 63)
               (ts-nc-live-window-p 128 pins prior))
    (ts-vns-entry-p (1+ row) ell pos limit (nthcdr 128 pins) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :use ((:instance ts-vtxn-first-row (head 0) (probe 0)) (:instance ts-vtxn-next-inputs (end 64)))
   :in-theory (union-theories '(ts-vns-entry-p acl2::nth-of-nthcdr natp
        (:e unsigned-byte-p) (:e <) (:e zp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-vtxn-induct (n row pins prior)
 (if (zp n) (list row pins prior)
  (ts-vtxn-induct (1- n) (1+ row) (nthcdr 128 pins) (ts-mp-state-at 128 pins prior)))))

(local (defthmd ts-vtxn-row-arithmetic
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
  (and (natp (1- n)) (natp (1+ row)) (< row 64) (<= (+ (1+ row) (1- n)) 64)
       (equal (+ (1+ row) (1- n)) (+ row n)) (natp (* 128 n)) (natp (* 128 (1- n)))
       (<= 128 (* 128 n)) (equal (+ 128 (* 128 (1- n))) (* 128 n))
       (implies (< 1 n) (< row 63))))
 :hints (("Goal" :in-theory (enable natp posp)))))

(local (defthmd ts-vtxn-entry-row-is-natural
 (implies (ts-vns-entry-p row ell pos limit pins prior) (and (natp row) (< row 64)))
 :hints (("Goal" :in-theory (union-theories '(ts-vns-entry-p) (theory 'minimal-theory))))))

(local (defthmd ts-vtxn-clock-arithmetic
 (implies (posp n)
  (and (natp (* 128 n)) (natp (* 128 (1- n))) (<= 128 (* 128 n))
       (equal (+ 128 (* 128 (1- n))) (* 128 n))))
 :hints (("Goal" :in-theory (enable natp posp)))))

(local (defthmd ts-vtxn-suffix-bridges
 (let ((rest (* 128 (1- n))) (clocks (* 128 n))
       (shifted (nthcdr 128 pins)) (next (ts-mp-state-at 128 pins prior)))
  (implies (and (posp n) (ts-nc-live-window-p clocks pins prior))
    (and (ts-nc-live-window-p 128 pins prior) (ts-nc-live-window-p rest shifted next)
         (equal (ts-mp-state-at rest shifted next) (ts-mp-state-at clocks pins prior))
         (equal (nth rest shifted) (nth clocks pins)))))
 :hints (("Goal" :use (ts-vtxn-clock-arithmetic
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 128 n)) (i 128))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 128) (n (* 128 (1- n))))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 128) (j (* 128 (1- n)))))
  :in-theory (union-theories '(acl2::commutativity-of-+ acl2::nth-of-nthcdr acl2::nfix-when-natp (:e natp) (:e nfix) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-normalization-row-range
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior))
   (ts-kframe-interval-p 52 52 128 pins prior))
 :hints (("Goal" :use (ts-vtxn-first-row-ready
   (:instance ts-vnc-each-of-the-128-row-clocks-supplies-its-memory-and-divider-contacts
       (i (ts-kframe-interval-p-witness 52 52 128 pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-factor-clock-p (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-normalization-row-preserves-cache
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (booleanp v))
   (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at 128 pins prior)) (ts-kbus-original v head col inner cache-layer prior)))
 :hints (("Goal" :use (ts-kframe-normalization-row-range
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word (lo 52) (hi 52) (n 128) (ell cache-layer)))
  :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-all-attention-normalization-rows-preserve-every-cache-word
 (let ((clocks (* 128 n)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (<= (+ row n) 64)
                (ts-nc-live-window-p clocks pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at clocks pins prior)) (ts-kbus-original v head col inner cache-layer prior))))
 :hints (("Goal" :induct (ts-vtxn-induct n row pins prior)
   :in-theory (union-theories '((:induction ts-vtxn-induct) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal n 1))
   :use (ts-vtxn-row-arithmetic ts-vtxn-entry-row-is-natural ts-vtxn-next-entry
            ts-kframe-normalization-row-preserves-cache ts-vtxn-suffix-bridges)
   :in-theory (union-theories '(natp posp zp (:e <) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))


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

(local (defthmd ts-lprob-original-time
 (implies (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
    (and (ts-rwalk-domain ell pos limit) (natp (ts-lprob-scale-span pos)) (natp (ts-probs-span pos))
         (natp (ts-lprob-layer-span pos))))
 :hints (("Goal" :use (ts-lscale-domain)
    :in-theory (e/d (ts-lprob-layer-origin-p ts-rwalk-domain ts-lprob-scale-span ts-lprob-layer-span ts-probs-span natp unsigned-byte-p integer-range-p)
      (ts-lscale-origin-p ts-nc-live-window-p))))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lprob-scaled-word-width
 (unsigned-byte-p 40 (ts-scw-scaled x))
 :hints (("Goal" :in-theory (enable ts-scw-scaled bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-lprob-max-fold-width
 (implies (posp n) (unsigned-byte-p 48 (ts-grid-max-fold n head prior)))
 :hints (("Goal" :expand ((ts-grid-max-fold n head prior))
    :in-theory (enable ts-hmax-word bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-lprob-binary-at-each-exponential-cell
 (let* ((end (ts-lprob-scale-span pos))
        (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p head col ell pos limit))
   (ts-probs-inputs head col out)))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-enter-scaling
     (:instance ts-lscale-grid-through (head 7) (col pos))
     (:instance ts-latt-index (h head) (j col))
     (:instance ts-lprob-max-fold-width (n (1+ pos)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
     (:instance ts-lprob-scaled-word-width
       (x (ts-ard-word :score (logapp 7 col head) (ts-mp-state-at (ts-awalk-span pos) pins prior))))
     (:instance ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum
       (probe (logapp 7 col head)) (hprobe head) (pins (nthcdr (ts-awalk-span pos) pins))
       (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
     ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller)
   :in-theory (union-theories '(ts-lprob-scale-span ts-latt-point-p ts-cell-coordinates-p ts-rwalk-domain
      ts-probs-inputs ts-hmax-inputs ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      unsigned-byte-p integer-range-p posp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-lprob-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
 (implies (ts-cell-coordinates-p head col ell pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) ell pos limit))))) :rule-classes nil))

(local (defthmd ts-lprob-bounds
 (implies (ts-cell-coordinates-p head col ell pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) ell pos limit))))
 :hints (("Goal" :use ((:instance ts-lprob-bounds-bits (h head) (c col) (p pos) (l ell) (e limit))) :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defun ts-lprob-enumerate (head col pos)
 (declare (xargs :measure (+ (* 128 (nfix head)) (nfix col)) :hints (("Goal" :in-theory (enable ts-aclr-first ts-aclr-prev-head ts-aclr-prev-col natp zp nfix)))))
 (if (and (natp head) (natp col) (natp pos) (< pos 128) (not (ts-aclr-first head col)))
   (1+ (ts-lprob-enumerate (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) pos)) 0)))

(local (defthmd ts-lprob-all-inputs
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p head col ell pos limit))
 (ts-probs-inputs-through head col pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)))
 :hints (("Goal" :induct (ts-lprob-enumerate head col pos) :in-theory (union-theories '((:induction ts-lprob-enumerate)) (theory 'minimal-theory)))
 ("Subgoal *1/1" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/2" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/3" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/4" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/5" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/6" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lprob-ready-final-row
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p 7 pos ell pos limit))
 :hints (("Goal" :use (ts-lscale-domain)
   :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain (:e unsigned-byte-p) (:e <)) (theory 'minimal-theory))))))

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

(local (defthmd ts-kframe-value-loop-holds-every-cache-word
 (implies (and (ts-vframe-entry-p layer pos limit pins prior) (natp n)
               (<= n (ts-vwalk-span pos)) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at n pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (
   (:instance ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
      (ell layer) (probe 0) (head 0))
   ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction)
  :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-score-and-scale-hold-every-cache-word
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (booleanp v))
  (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at (ts-lprob-scale-span pos) pins prior))
         (ts-kbus-original v head col inner cache-layer prior)))
 :hints (("Goal" :use (
   ts-lscale-domain ts-lscale-enter-scaling
   (:instance ts-aframe-every-score-loop-prefix-preserves-the-original-projections-and-excludes-every-cache-write
       (n (ts-awalk-span pos)) (bank :q) (probe 0))
   (:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
       (n (ts-awalk-span pos)) (ell cache-layer))
   (:instance ts-kframe-score-scaling-and-head-maximum-clocks-hold-every-cache-word
        (layer ell) (ell cache-layer) (pins (nthcdr (ts-awalk-span pos) pins))
        (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (k (ts-awalk-span pos)) (j (ts-scale-span pos))))
  :in-theory (union-theories '(ts-lprob-scale-span ts-lscale-origin-p ts-vtk-scale-entry-p ts-cell-loop-p
    (:e member-equal) (:e unsigned-byte-p)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-score-through-probability-holds-every-cache-word
 (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape) (booleanp v))
  (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at (ts-lprob-layer-span pos) pins prior))
         (ts-kbus-original v head col inner cache-layer prior)))
 :hints (("Goal" :use (
    ts-lprob-original-time ts-lprob-ready-final-row
    ts-lprob-the-scaling-clock-history-reaches-the-original-fitted-probability-loop
    (:instance ts-lprob-all-inputs (head 7) (col pos))
    ts-kframe-score-and-scale-hold-every-cache-word
    (:instance ts-kframe-the-probability-sweep-preserves-every-cache-word
       (cache-head head) (cache-col col) (cache-inner inner)
       (pins (nthcdr (ts-lprob-scale-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (k (ts-lprob-scale-span pos)) (j (ts-probs-span pos))))
  :in-theory (union-theories '(ts-lprob-layer-origin-p ts-lprob-layer-span) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-value-and-normalization-hold-the-cache
 (implies (and (ts-vframe-entry-p ell pos limit pins prior)
               (ts-lvalue-entry-agrees-p ell pos prior ram tape)
               (ts-nc-live-window-p (+ (ts-vwalk-span pos) 8192) pins prior)
               (booleanp v))
    (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at (+ (ts-vwalk-span pos) 8192) pins prior))
           (ts-kbus-original v head col inner cache-layer prior)))
 :hints (("Goal" :use (ts-lvalue-matching-probabilities-and-cached-values-establish-all-physical-normalizer-inputs
       ts-lvalue-domain ts-vns-value-entry ts-vns-span-natural
       (:instance ts-kframe-value-loop-holds-every-cache-word (n (ts-vwalk-span pos)) (layer ell) (ell cache-layer))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-vwalk-span pos)) (n 8192))
       (:instance ts-kframe-all-attention-normalization-rows-preserve-every-cache-word
         (n 64) (row 0) (pins (nthcdr (ts-vwalk-span pos) pins)) (prior (ts-mp-state-at (ts-vwalk-span pos) pins prior))))
  :in-theory (union-theories '(ts-vframe-entry-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      acl2::commutativity-of-+ (:e <) (:e natp) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-complete-fitted-attention-span-preserves-every-cache-word
 (implies (and (ts-latt-from-score-p ell pos limit pins prior ram tape) (booleanp v))
  (equal (ts-kbus-original v head col inner cache-layer (ts-mp-state-at (ts-latt-clock-span pos) pins prior)) (ts-kbus-original v head col inner cache-layer prior)))
 :hints (("Goal" :use (ts-latt-clock-geometry ts-latt-value-entry-fitted
       ts-lprob-the-complete-score-and-probability-prefix-supplies-the-executable-value-inputs
       ts-kframe-score-through-probability-holds-every-cache-word
       (:instance ts-kframe-value-and-normalization-hold-the-cache
         (pins (nthcdr (ts-lprob-layer-span pos) pins)) (prior (ts-mp-state-at (ts-lprob-layer-span pos) pins prior))
         (ram (ts-lscale-reference-after ell pos ram tape))))
    :in-theory (union-theories '(ts-latt-from-score-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
