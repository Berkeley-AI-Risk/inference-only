; Track the original residual across the cache, score, probability, and
; value clocks up to the first output-projection clock.
(in-package "SV")
(include-book "fitted-trained-first-token-layer-tail" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vtx-no-residual-store-p (env)
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-x-writers*)))))
(defun ts-vtx-read-only-span-p (n pins prior)
 (if (zp n) t
  (let ((i (1- n)))
   (and (ts-qn-bits-p (nth i pins))
        (ts-vtx-no-residual-store-p (ts-mp-env-at i pins prior))
        (ts-vtx-read-only-span-p i pins prior)))))
(local (defun ts-vtx-count (n) (if (zp n) 0 (1+ (ts-vtx-count (1- n))))))
(defthmd ts-vtx-any-clock-interval-without-an-activation-store-preserves-all-residual-words
 (implies (and (ts-vtx-read-only-span-p n pins prior) (unsigned-byte-p 6 probe) (natp n))
  (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-vtx-count n)
   :in-theory (union-theories '((:induction ts-vtx-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell
     (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :expand ((ts-vtx-read-only-span-p n pins prior) (ts-mp-state-at n pins prior))
   :in-theory (union-theories '(ts-vtx-no-residual-store-p ts-mp-env-at natp zp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp zp) (theory 'minimal-theory)))))
(local (defthmd ts-vtx-cursor-pc
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
       (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vtx-range-contains-no-writer
 (implies (and (natp pc) (<= 38 pc) (<= pc 52))
   (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-x-writers*))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))

(defun-sk ts-vtx-attention-pcs-p (n pins prior)
 (forall i
   (implies (and (natp i) (< i n))
    (let ((pc (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior))))
     (and (natp pc) (<= 38 pc) (<= pc 52)))))
 :rewrite :direct)
(local (defthmd ts-vtx-cursor-frame-clock
 (implies (and (posp n) (ts-nc-live-window-p n pins prior) (ts-vtx-attention-pcs-p n pins prior))
  (and (ts-qn-bits-p (nth (1- n) pins))
       (ts-vtx-no-residual-store-p (ts-mp-env-at (1- n) pins prior))
       (ts-vtx-attention-pcs-p (1- n) pins prior)))
 :hints (("Goal" :use (
   (:instance ts-vtx-attention-pcs-p-necc (i (1- n)))
   (:instance ts-vtx-attention-pcs-p-necc (i (ts-vtx-attention-pcs-p-witness (1- n) pins prior)))
   (:instance ts-vtx-range-contains-no-writer (pc (svex-eval (ts-launch-observe :pc) (ts-mp-env-at (1- n) pins prior)))))
  :expand ((ts-nc-live-window-p n pins prior) (ts-vtx-attention-pcs-p (1- n) pins prior))
  :in-theory (union-theories '(ts-vtx-no-residual-store-p natp posp zp)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtx-attention-pcs-read-only
 (implies (and (natp n) (ts-nc-live-window-p n pins prior) (ts-vtx-attention-pcs-p n pins prior))
   (ts-vtx-read-only-span-p n pins prior))
 :hints (("Goal" :induct (ts-vtx-count n)
   :in-theory (union-theories '((:induction ts-vtx-count) natp zp ts-nc-live-window-p) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-vtx-cursor-frame-clock)
   :expand ((ts-vtx-read-only-span-p n pins prior) (ts-nc-live-window-p n pins prior))
   :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vtx-read-only-span-p 0 pins prior))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-vtx-the-complete-preprojection-range-leaves-the-residual-word-unchanged
 (implies (and (natp n) (ts-nc-live-window-p n pins prior) (ts-vtx-attention-pcs-p n pins prior)
               (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtx-attention-pcs-read-only ts-vtx-any-clock-interval-without-an-activation-store-preserves-all-residual-words)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vtx-cache-coordinate-field
 (implies (and (natp i) (< i 512))
    (and (natp (nth 2 (ts-kwalk-coordinate i ell pos limit)))
         (<= 38 (nth 2 (ts-kwalk-coordinate i ell pos limit)))
         (<= (nth 2 (ts-kwalk-coordinate i ell pos limit)) 52)))
 :hints (("Goal" :in-theory (enable ts-kwalk-coordinate ts-rwalk-point ts-kwalk-site)))))
(local (defthmd ts-vtx-cache-copy-range
 (implies (ts-kwalk-entry-p ell pos limit pins prior)
   (ts-vtx-attention-pcs-p 512 pins prior))
 :hints (("Goal" :use (
   (:instance ts-kwalk-one-cache-entry-determines-every-clock-through-the-first-attention-instruction
     (n (ts-vtx-attention-pcs-p-witness 512 pins prior)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 512) (i (ts-vtx-attention-pcs-p-witness 512 pins prior)))
   (:instance ts-vtx-cache-coordinate-field (i (ts-vtx-attention-pcs-p-witness 512 pins prior)))
   (:instance ts-vtx-cursor-pc (env (ts-mp-env-at (ts-vtx-attention-pcs-p-witness 512 pins prior) pins prior))))
  :in-theory (union-theories '(ts-vtx-attention-pcs-p ts-kwalk-entry-p ts-resreg-state-p ts-mp-env-at
     (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtx-the-512-cache-copy-clocks-hold-every-residual-word
 (implies (and (ts-kwalk-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at 512 pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtx-cache-copy-range (:instance ts-vtx-the-complete-preprojection-range-leaves-the-residual-word-unchanged (n 512)))
     :in-theory (union-theories '(ts-kwalk-entry-p (:e natp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-vtx-score-start
 (let ((s (ts-awalk-point 40 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-awalk-running-p s ell pos limit) (equal (ts-awalk-left s) (ts-awalk-span pos)) (natp (ts-awalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-awalk-point ts-awalk-running-p ts-awalk-active-p ts-awalk-left ts-awalk-remaining ts-awalk-span
   ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vtx-running-score-site
 (implies (ts-awalk-running-p s ell pos limit)
  (and (natp (nth 2 s)) (<= 38 (nth 2 s)) (<= (nth 2 s) 52)))
 :hints (("Goal" :in-theory (e/d (ts-awalk-running-p ts-awalk-active-p) (ts-rwalk-domain))))))
(local (defthmd ts-vtx-score-range
 (let ((n (ts-awalk-span pos)))
  (implies (ts-aslot-entry-p ell pos limit pins prior)
   (ts-vtx-attention-pcs-p n pins prior)))
 :hints (("Goal" :use (ts-vtx-score-start
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-awalk-span pos))
        (i (ts-vtx-attention-pcs-p-witness (ts-awalk-span pos) pins prior)))
   (:instance ts-awalk-every-live-clock-follows-the-head-position-and-component-loops
     (start (ts-awalk-point 40 0 0 0 0 ell pos limit))
     (n (ts-vtx-attention-pcs-p-witness (ts-awalk-span pos) pins prior)))
   (:instance ts-vtx-running-score-site (s (ts-awalk-at (ts-vtx-attention-pcs-p-witness (ts-awalk-span pos) pins prior)
           (ts-awalk-point 40 0 0 0 0 ell pos limit))))
   (:instance ts-vtx-cursor-pc (env (ts-mp-env-at (ts-vtx-attention-pcs-p-witness (ts-awalk-span pos) pins prior) pins prior))))
  :in-theory (union-theories '(ts-aslot-entry-p ts-vtx-attention-pcs-p ts-resreg-state-p ts-mp-env-at
         (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtx-the-full-score-traversal-holds-every-residual-word
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-awalk-span pos) pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtx-score-range ts-vtx-score-start
     (:instance ts-vtx-the-complete-preprojection-range-leaves-the-residual-word-unchanged (n (ts-awalk-span pos))))
    :in-theory (union-theories '(ts-aslot-entry-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vtx-scale-start
 (let ((s (ts-scale-point 44 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-scale-running-p s ell pos limit) (equal (ts-scale-at-time s) 0) (natp (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-scale-running-p ts-scale-p ts-scale-point ts-awalk-point
     ts-scale-at-time ts-scale-time ts-scale-before ts-scale-span ts-rwalk-domain natp unsigned-byte-p integer-range-p)
     (ts-resreg-state-p))))))
(local (defthmd ts-vtx-scaling-range
 (implies (ts-vtk-scale-entry-p ell pos limit pins prior)
   (ts-vtx-attention-pcs-p (ts-scale-span pos) pins prior))
 :hints (("Goal" :use (ts-vtx-scale-start
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-span pos))
       (i (ts-vtx-attention-pcs-p-witness (ts-scale-span pos) pins prior)))
   (:instance ts-scale-every-live-clock-visits-the-required-head-position-and-instruction
      (start (ts-scale-point 44 0 0 0 ell pos limit))
      (n (ts-vtx-attention-pcs-p-witness (ts-scale-span pos) pins prior)))
   (:instance ts-vtx-cursor-pc
      (env (ts-mp-env-at (ts-vtx-attention-pcs-p-witness (ts-scale-span pos) pins prior) pins prior))))
  :in-theory (union-theories '(ts-vtx-attention-pcs-p ts-vtk-scale-entry-p ts-scale-running-p ts-scale-p ts-resreg-state-p
    ts-mp-env-at natp acl2::unicity-of-0 fix member-equal car-cons cdr-cons
    (:e unsigned-byte-p) (:e <) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtx-score-scaling-and-head-maximum-clocks-hold-every-residual-word
 (implies (and (ts-vtk-scale-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-scale-span pos) pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtx-scaling-range ts-vtx-scale-start
    (:instance ts-vtx-the-complete-preprojection-range-leaves-the-residual-word-unchanged (n (ts-scale-span pos))))
  :in-theory (union-theories '(ts-vtk-scale-entry-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-vtx-value-start
 (let ((s (ts-vwalk-point 50 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-vwalk-running-p s ell pos limit) (equal (ts-vwalk-rank s) 0) (natp (ts-vwalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-vwalk-point ts-awalk-point ts-vwalk-running-p ts-vwalk-legal
  ts-vwalk-rank ts-vwalk-time ts-vwalk-span ts-rwalk-domain unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vtx-values-range
 (implies (ts-vframe-entry-p ell pos limit pins prior)
   (ts-vtx-attention-pcs-p (ts-vwalk-span pos) pins prior))
 :hints (("Goal" :use (ts-vtx-value-start
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-vwalk-span pos))
       (i (ts-vtx-attention-pcs-p-witness (ts-vwalk-span pos) pins prior)))
   (:instance ts-vwalk-each-live-clock-visits-the-required-value-row
      (start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (n (ts-vtx-attention-pcs-p-witness (ts-vwalk-span pos) pins prior)))
   (:instance ts-vtx-cursor-pc
      (env (ts-mp-env-at (ts-vtx-attention-pcs-p-witness (ts-vwalk-span pos) pins prior) pins prior))))
  :in-theory (union-theories '(ts-vtx-attention-pcs-p ts-vframe-entry-p ts-vwalk-running-p ts-vwalk-legal ts-resreg-state-p
    ts-mp-env-at natp acl2::unicity-of-0 fix member-equal car-cons cdr-cons
    (:e unsigned-byte-p) (:e <) (:e equal) (:e consp) (:e car) (:e cdr))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtx-value-clear-and-accumulation-clocks-hold-every-residual-word
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-vwalk-span pos) pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtx-values-range ts-vtx-value-start
    (:instance ts-vtx-the-complete-preprojection-range-leaves-the-residual-word-unchanged (n (ts-vwalk-span pos))))
  :in-theory (union-theories '(ts-vframe-entry-p) (theory 'minimal-theory))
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

(local (defthmd ts-vtxp-cell-quiet-pc
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
                 (natp i) (< i 24))
    (and (ts-qn-bits-p (nth i pins))
         (ts-vtx-no-residual-store-p env))))
 :hints (("Goal" :cases ((< i 8) (< i 16))
 :use (ts-vtxp-sum-entry ts-vtxp-shifted-sum-clock
       (:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts)
       (:instance ts-vtxp-cell-second-instruction)
       (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
         (i (- i 16)) (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior)))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 16) (j (- i 16))))
 :in-theory (union-theories '(ts-prob-cell-entry ts-vtx-no-residual-store-p ts-factor-clock-p natp (:e member-equal)
      (:e unsigned-byte-p) (:e <) (:e natp) (:e equal))
   (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtxp-cell-contains-only-residual-readers
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
              (natp n) (<= n 24))
   (ts-vtx-read-only-span-p n pins prior))
 :hints (("Goal" :induct (ts-vtx-count n)
   :in-theory (union-theories '((:induction ts-vtx-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vtxp-cell-quiet-pc (i (1- n))))
    :expand ((ts-vtx-read-only-span-p n pins prior))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vtx-read-only-span-p 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(defthmd ts-vtxp-all-24-probability-cell-clocks-hold-every-residual-word
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at 24 pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-vtxp-cell-contains-only-residual-readers (n 24))
   (:instance ts-vtx-any-clock-interval-without-an-activation-store-preserves-all-residual-words (n 24)))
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
(local (defthmd ts-vtxp-probs-one-cell
 (let* ((k (ts-probs-time head col pos)) (now (ts-mp-state-at k pins prior)))
  (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
         (ts-probs-inputs head col prior) (ts-probs-prefix head col ell pos limit pins prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-mp-state-at (+ k 24) pins prior))
           (ts-x-word probe now))))
 :hints (("Goal" :use (ts-vtxp-probs-entry-shift ts-vtxp-probs-order-holds
       (:instance ts-vtxp-probs-shift-clock (k (ts-probs-time head col pos)))
       (:instance ts-vtxp-probs-cell-inputs (st (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
       (:instance ts-vtxp-all-24-probability-cell-clocks-hold-every-residual-word
         (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior))
         (pins (nthcdr (ts-probs-time head col pos) pins))))
  :in-theory (union-theories '(ts-probs-prefix ts-probs-order) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtxp-probs-first-cell
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
               (ts-aclr-first head col) (ts-probs-inputs head col prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (+ (ts-probs-time head col pos) 24) pins prior))
          (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtxp-probs-window-size ts-vtxp-probs-order-holds
       ts-vtxp-all-24-probability-cell-clocks-hold-every-residual-word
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
(local (defthmd ts-vtxp-probs-one-cell-to-original
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
       (ts-probs-inputs-through head col pos prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-mp-state-at (+ (ts-probs-time head col pos) 24) pins prior))
           (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-probs-inputs-through head col pos prior)
    :in-theory (union-theories '((:induction ts-probs-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/1" :use ts-vtxp-probs-first-cell
    :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/2" :use (ts-vtxp-probs-order-holds ts-vtxp-probs-next-prefix ts-vtxp-probs-one-cell)
    :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (union-theories '(ts-probs-order) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/4" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/5" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/6" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/7" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory)))))
(defthmd ts-vtxp-the-probability-sweep-preserves-every-original-residual-word
 (implies (and (ts-probs-loop-p ell pos limit pins prior) (ts-probs-inputs-through 7 pos pos prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at (ts-probs-span pos) pins prior))
          (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-vtxp-probs-end-observers-holds (probe 0) (head-probe 0))
     (:instance ts-vtxp-probs-one-cell-to-original (head 7) (col pos)))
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
(local (defthmd ts-vtxn-first-row-range
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior))
   (ts-vtx-attention-pcs-p 128 pins prior))
 :hints (("Goal" :use (ts-vtxn-first-row-ready
   (:instance ts-vnc-each-of-the-128-row-clocks-supplies-its-memory-and-divider-contacts
       (i (ts-vtx-attention-pcs-p-witness 128 pins prior))))
  :in-theory (union-theories '(ts-vtx-attention-pcs-p ts-factor-clock-p (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtxn-first-row-residual-frame
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at 128 pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use (ts-vtxn-first-row-range
   (:instance ts-vtx-the-complete-preprojection-range-leaves-the-residual-word-unchanged (n 128)))
  :in-theory (union-theories '((:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vtxn-all-attention-normalization-rows-hold-every-original-residual-word
 (let ((clocks (* 128 n)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (<= (+ row n) 64)
                (ts-nc-live-window-p clocks pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at clocks pins prior)) (ts-x-word probe prior))))
 :hints (("Goal" :induct (ts-vtxn-induct n row pins prior)
   :in-theory (union-theories '((:induction ts-vtxn-induct) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal n 1))
   :use (ts-vtxn-row-arithmetic ts-vtxn-entry-row-is-natural ts-vtxn-next-entry
            ts-vtxn-first-row-residual-frame ts-vtxn-suffix-bridges)
   :in-theory (union-theories '(natp posp zp (:e <) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))
