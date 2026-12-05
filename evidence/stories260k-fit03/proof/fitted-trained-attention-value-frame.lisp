(in-package "SV")
(include-book "fitted-trained-attention-value-clear-sweep" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-vframe-select-is-framed
 (implies (natp offset) (equal (4vec-concat 16 (4vec-part-select offset 16 val) 0) (4vec-part-select offset 16 val)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-part-select 4vec-zero-ext 4vec-shift-core 4vec-rsh bitops::loghead-of-loghead-1)))))
(local (defthmd ts-vframe-natural-offset
 (implies (unsigned-byte-p 10 probe) (natp (* 16 probe)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vframe-prob-word
 (implies (unsigned-byte-p 10 probe)
  (equal (ts-ard-word :prob probe prior)
   (ts-ard-pack :prob (ts-awr-word :prob 0 probe prior) (ts-awr-word :prob 1 probe prior) 0)))
 :hints (("Goal" :use ts-vframe-natural-offset :in-theory (union-theories '(ts-ard-word ts-awr-word ts-ard-plane-word ts-vframe-select-is-framed
    acl2::unsigned-byte-p-forward (:e ts-ard-width) natp  (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-vframe-prob-enable
 (implies (and (ts-qa-clock-p env) (member-equal (svex-eval (ts-launch-observe :pc) env) '(50 51))
               (member-equal plane '(0 1)))
   (equal (svex-eval (ts-aw-enable :prob plane) env) 0))
 :hints (("Goal" :use ((:instance ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks (bank :prob)))
   :in-theory (union-theories '(ts-aw-write-p member-equal (:e ts-ard-planes) (:e ts-aw-fast) (:e ts-aw-slow)
            (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vframe-the-value-clocks-hold-probabilities-and-head-denominators
 (let* ((env (ts-qn-env pin prior)) (pc (svex-eval (ts-launch-observe :pc) env)) (next (ts-row-state-after prior pin)))
  (implies (and (ts-qa-clock-p env) (ts-qn-bits-p pin) (member-equal pc '(50 51))
                (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head))
   (and (equal (ts-ard-word :prob probe next) (ts-ard-word :prob probe prior))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head prior))
        (ts-kpage-away-p v pc))))
 :hints (("Goal" :use ((:instance ts-vframe-prob-enable (plane 0) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 0) (bank :prob))
      (:instance ts-vframe-prob-enable (plane 1) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 1) (bank :prob))
      (:instance ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
        (bank :sum) (n 40) (probe head)))
  :in-theory (union-theories '(ts-vframe-prob-word ts-awr-row-p ts-ahead-write-p ts-kpage-away-p member-equal
      (:e unsigned-byte-p) (:e ts-ahead-width) (:e ts-ahead-writers) (:e natp) (:e <) (:e ts-ard-planes) (:e ts-ard-wide)
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defun ts-vframe-entry-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit)
      (ts-resreg-state-p (ts-vwalk-point 50 0 0 0 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-vwalk-span pos) pins prior)))
(local (defthmd ts-vframe-start
 (let ((s (ts-vwalk-point 50 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-vwalk-running-p s ell pos limit) (equal (ts-vwalk-rank s) 0) (natp (ts-vwalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-vwalk-point ts-awalk-point ts-vwalk-running-p ts-vwalk-legal
  ts-vwalk-rank ts-vwalk-time ts-vwalk-span ts-rwalk-domain unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vframe-zero-prefix (implies (natp i) (equal (+ 0 i) i))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vframe-index-live
 (implies (and (natp i) (natp n) (< i n) (ts-nc-live-window-p n pins prior))
  (and (ts-qn-bits-p (nth i pins))
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :induct (ts-nc-live-window-p n pins prior)
                 :in-theory (union-theories '(ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vframe-state-live
 (let ((s (ts-vwalk-at i (ts-vwalk-point 50 0 0 0 0 ell pos limit))))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp i) (< i (ts-vwalk-span pos)))
   (and (ts-resreg-state-p s (nth i pins) (ts-mp-state-at i pins prior)) (ts-vwalk-running-p s ell pos limit)
        (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))))
 :hints (("Goal" :use (ts-vframe-start
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-vwalk-span pos)))
    (:instance ts-vframe-index-live (n (ts-vwalk-span pos)))
    (:instance ts-vwalk-each-live-clock-visits-the-required-value-row
      (start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (n i)))
   :in-theory (union-theories '(ts-vframe-entry-p ts-vframe-zero-prefix) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vframe-live-ports
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-vwalk-running-p s ell pos limit) (ts-resreg-state-p s pin prior)
               (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-qa-clock-p env) (member-equal (svex-eval (ts-launch-observe :pc) env) '(50 51)))))
 :hints (("Goal" :in-theory (union-theories '(ts-vwalk-running-p ts-vwalk-legal ts-vwalk-point ts-awalk-point
     ts-resreg-state-p ts-body-state ts-gain-row ts-qa-clock-p acl2::cons-equal car-cons cdr-cons member-equal
     unsigned-byte-p integer-range-p (:e expt) (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vframe-clock
 (let* ((env (ts-mp-env-at i pins prior)) (p (nth i pins)) (st (ts-mp-state-at i pins prior))
        (next (ts-row-state-after st p)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp i) (< i (ts-vwalk-span pos))
               (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head))
   (and (equal (ts-ard-word :prob probe next) (ts-ard-word :prob probe st))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head st))
        (ts-qn-bits-p p) (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) env)))))
 :hints (("Goal" :use (ts-vframe-state-live
    (:instance ts-vframe-live-ports (s (ts-vwalk-at i (ts-vwalk-point 50 0 0 0 0 ell pos limit)))
        (prior (ts-mp-state-at i pins prior)) (pin (nth i pins)))
    (:instance ts-vframe-the-value-clocks-hold-probabilities-and-head-denominators
        (prior (ts-mp-state-at i pins prior)) (pin (nth i pins))))
   :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vframe-prev
 (implies (and (posp n) (integerp span) (<= n span))
  (and (natp (1- n)) (<= (1- n) span) (< (1- n) span))) :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
 (let ((next (ts-mp-state-at n pins prior)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp n) (<= n (ts-vwalk-span pos))
               (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head))
   (and (equal (ts-ard-word :prob probe next) (ts-ard-word :prob probe prior))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head prior))
        (ts-kpage-span-p v n pins prior))))
 :hints (("Goal" :induct (ts-mp-state-at n pins prior) :in-theory (union-theories '((:induction ts-mp-state-at) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-vframe-prev (span (ts-vwalk-span pos))) ts-vframe-start (:instance ts-vframe-clock (i (1- n))))
    :expand ((ts-kpage-span-p v n pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-vframe-entry-p natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior) (ts-kpage-span-p v 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)))))


(defthmd ts-vframe-every-value-sweep-prefix-retains-the-original-cached-value-word
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp n) (<= n (ts-vwalk-span pos)))
  (equal (ts-kbus-original t head col inner ell (ts-mp-state-at n pins prior))
         (ts-kbus-original t head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
    (probe 0) (head 0) (v t))
    (:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction (v t)))
  :in-theory (union-theories '((:e booleanp) (:e unsigned-byte-p)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-vframe-tape-time-domain
 (implies (ts-pt-origin pos limit pins prior tape)
  (and (ts-rwalk-domain 0 pos limit) (natp (ts-pt-end pos)) (natp (ts-vwalk-span pos))))
 :hints (("Goal" :in-theory (e/d (ts-pt-origin ts-kwalk-tape-entry-p ts-pt-end ts-gt-end ts-gt-start
    ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span ts-rwalk-domain natp unsigned-byte-p integer-range-p)
    (ts-nc-live-window-p ts-tailroot-state-p ts-dual-lut-ready-p ts-ti-word ts-ed-coordinate nth))))))
(local (defthmd ts-vframe-tape-entry
 (let ((from (ts-pt-end pos)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-nc-live-window-p (+ from (ts-vwalk-span pos)) pins prior)
                (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
   (ts-vframe-entry-p 0 pos limit (nthcdr from pins) (ts-mp-state-at from pins prior))))
 :hints (("Goal" :use (ts-vframe-tape-time-domain
    (:instance ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
      (head 0) (col 0) (ram nil))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-pt-end pos)) (n (ts-vwalk-span pos))))
   :in-theory (union-theories '(ts-vframe-entry-p ts-vframe-zero-prefix ts-eprob-point ts-vwalk-point
     ts-rwalk-domain unsigned-byte-p integer-range-p (:e expt) acl2::nth-of-nthcdr acl2::nfix-when-natp
     (:e nfix) (:e natp) (:e <) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vframe-row-bounds
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col))
   (and (unsigned-byte-p 10 (logapp 7 col head)) (unsigned-byte-p 4 head)))
 :hints (("Goal" :in-theory (e/d (unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p) (logapp))))))
(defthmd ts-vframe-the-original-model-probabilities-and-sums-hold-at-every-value-sweep-clock
 (let* ((from (ts-pt-end pos)) (st (ts-mp-state-at (+ from n) pins prior)))
  (implies (and (ts-pt-origin pos limit pins prior tape) (ts-nc-live-window-p (+ from (ts-vwalk-span pos)) pins prior)
        (ts-atape-prior-keys-p 7 pos 7 pos pins prior) (natp n) (<= n (ts-vwalk-span pos))
        (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
   (and (equal (ts-ard-word :prob (logapp 7 col head) st) (ts-pt-probability head col pos ram tape pins prior))
        (equal (ts-ahead-word :sum 40 head st) (ts-pt-denominator (1+ pos) head pos ram tape pins prior))
        (equal (ts-kbus-original t head col inner 0 st)
               (ts-kbus-original t head col inner 0 (ts-mp-state-at from pins prior))))))
 :hints (("Goal" :use (ts-vframe-tape-entry ts-vframe-tape-time-domain ts-vframe-row-bounds
        ts-pt-the-trained-tape-and-retained-keys-determine-the-first-layer-probabilities-and-nonzero-denominators
       (:instance ts-vframe-every-value-sweep-prefix-retains-the-original-cached-value-word
         (ell 0) (pins (nthcdr (ts-pt-end pos) pins)) (prior (ts-mp-state-at (ts-pt-end pos) pins prior)))
       (:instance ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
         (ell 0) (probe (logapp 7 col head)) (v t) (pins (nthcdr (ts-pt-end pos) pins))
         (prior (ts-mp-state-at (ts-pt-end pos) pins prior))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state commutativity-of-+ (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
