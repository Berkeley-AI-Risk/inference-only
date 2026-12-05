; Carry the registered exponential lookup across the 64 normalization rows into activation and temperature-one sampling.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-live-sweep" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-midexp-idle
 (iff (ts-dual-lut-idle env) (and (ts-exp-state-ready-p nil env) (equal (svex-eval (ts-exp-field "exp_valid" nil) env) 0)))
 :hints (("Goal" :in-theory (enable ts-dual-lut-idle ts-exp-state-ready-p bitp unsigned-byte-p integer-range-p)))))
(defthmd ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle
 (let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (ts-dual-lut-ready-p prior) (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env)))
      (ts-dual-lut-ready-p (ts-row-state-after prior p))))
 :hints (("Goal" :use ((:instance ts-exp-ready-state-advances-one-lookup-clock (env (ts-qn-env p prior)))
     (:instance ts-dual-lut-its-idle-condition-reads-only-registered-state)
     (:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p nil) (prior (ts-row-state-after prior p)))
     (:instance ts-exp-state-observation-agrees-across-the-edge (rst (car p)) (rx (cadr p)) (next-rst nil) (next-rx nil))
     (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_valid") (rst (car p)) (rx (cadr p)) (next-rst nil) (next-rx nil)))
   :in-theory (union-theories '(ts-midexp-idle ts-qn-env ts-qn-bits-p ts-row-state-after (:e member-equal) (:e car) (:e cdr) car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-midexp-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(defun ts-midexp-cursor (s)
 (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (unsigned-byte-p 8 (nth 2 s)) (< (nth 2 s) 99)
   (unsigned-byte-p 7 (nth 3 s)) (not (equal (car (s14-progress-decode (nth 2 s) (nth 8 s))) 2))))
(local (fgl::def-fgl-thm ts-midexp-checked-cursors
 (let ((i (loghead 8 i)) (b (if attention 6 63)) (row (loghead 6 row)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (and (< i 152) (ts-midclock-domain b row ell pos limit))
    (ts-midexp-cursor (ts-midslot-coordinate b i row ell pos limit)))) :rule-classes nil))
(local (defthmd ts-midexp-program-cursor
 (implies (and (ts-midslot-valid-p i) (ts-midclock-domain base row ell pos limit))
   (ts-midexp-cursor (ts-midslot-coordinate base i row ell pos limit)))
 :hints (("Goal" :use ((:instance ts-midexp-checked-cursors (attention (equal base 6))))
   :in-theory (union-theories '(ts-midslot-valid-p ts-midclock-domain member-equal acl2::loghead-identity car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midexp-cursor-meets-the-input-type
 (implies (and (ts-midexp-cursor (ts-body-state env)) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env))))
 :hints (("Goal" :use (ts-midexp-cursor-fields ts-engine-op-is-the-program-opcode)
    :in-theory (union-theories '(ts-midexp-cursor ts-engine-op ts-exp-inputs-ready-p ts-exp-numeric-issue-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midexp-every-normalization-row-clock-leaves-the-exponential-pipeline-idle
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
      (ts-midslot-aligned-p base i row ell pos limit (ts-qn-env p prior)) (ts-dual-lut-ready-p prior)
      (ts-qn-bits-p p) (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
     (ts-dual-lut-ready-p (ts-row-state-after prior p)))
 :hints (("Goal" :use (ts-midexp-program-cursor (:instance ts-midexp-cursor-meets-the-input-type (env (ts-qn-env p prior)))
         ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle)
  :in-theory (union-theories '(ts-midslot-aligned-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-midexp-count (n) (if (zp n) 0 (1+ (ts-midexp-count (1- n))))))
(local (defthmd ts-midexp-previous-age
 (implies (and (posp n) (<= n 152))
    (and (natp (1- n)) (<= (1- n) 152) (ts-midslot-valid-p (1- n))))
 :hints (("Goal" :in-theory (enable ts-midslot-valid-p unsigned-byte-p integer-range-p posp natp)))))
(defthmd ts-midexp-one-live-row-preserves-the-lookup-at-each-of-its-152-clocks
 (implies (and (natp n) (<= n 152) (ts-midlive-entry-p base row ell pos limit pins prior)
       (ts-dual-lut-ready-p prior) (ts-nc-live-window-p n pins prior))
     (ts-dual-lut-ready-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-midexp-count n) :in-theory (union-theories '((:induction ts-midexp-count) ts-nc-live-window-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midexp-previous-age
      (:instance ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule (n (1- n)))
      (:instance ts-midexp-every-normalization-row-clock-leaves-the-exponential-pipeline-idle (i (1- n))
          (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-midlive-entry-p ts-midslot-entry-p ts-midlive-prefix ts-mp-env-at natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))


(local (defun ts-midexp-sweep (n row pins prior)
 (if (zp n) (list row pins prior) (ts-midexp-sweep (1- n) (1+ row) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior)))))
(local (defthmd ts-midexp-clock-count
 (implies (posp n)
  (and (natp (* 152 n)) (<= 152 (* 152 n)) (natp (1- n)) (natp (* 152 (1- n))) (equal (+ 152 (* 152 (1- n))) (* 152 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-midexp-live-row
 (implies (and (posp n) (ts-nc-live-window-p (* 152 n) pins prior))
  (and (ts-nc-live-window-p 152 pins prior)
       (ts-nc-live-window-p (* 152 (1- n)) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midexp-clock-count
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 152 n)) (i 152))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 152) (n (* 152 (1- n)))))
   :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midexp-row-entry
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior))
   (ts-midlive-entry-p base row ell pos limit pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-midall-entry-p ts-midlive-entry-p ts-midslot-entry-p ts-midkeep-inputs-p ts-midall-at ts-midclock-domain unsigned-byte-p
       integer-range-p (:e expt) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midexp-next-index
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
   (and (unsigned-byte-p 6 row) (natp (1+ row)) (natp (1- n)) (equal (+ (1+ row) (1- n)) (+ row n)) (<= (+ (1+ row) (1- n)) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(local (defthmd ts-midexp-next-row
 (let ((after (ts-mp-state-at 152 pins prior)) (tail (nthcdr 152 pins)))
  (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior)
       (ts-nc-live-window-p 152 pins prior) (ts-dual-lut-ready-p prior))
    (and (ts-dual-lut-ready-p after) (ts-midall-entry-p base (1+ row) ell pos limit ram tape tail after))))
 :hints (("Goal" :use (ts-midexp-row-entry
   (:instance ts-midall-one-entry-supplies-all-subsequent-normalization-rows-and-the-matrix-entry-at-the-end (n 1))
   (:instance ts-midexp-one-live-row-preserves-the-lookup-at-each-of-its-152-clocks (n 152))
   (:instance ts-midlive-a-single-live-row-starting-on-its-original-inputs-writes-the-trained-value-without-assuming-engine-contacts (probe 0))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 152) (j 0)))
  :in-theory (union-theories '(ts-midall-entry-p ts-midkeep-inputs-p unsigned-byte-p integer-range-p natp acl2::commutativity-of-+
     (:e natp) (:e expt) (:e integerp) (:e <) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midexp-an-idle-lookup-at-the-first-row-is-still-idle-at-the-matrix-entry
 (implies (and (natp row) (natp n) (<= (+ row n) 64) (ts-midall-entry-p base row ell pos limit ram tape pins prior)
       (ts-nc-live-window-p (* 152 n) pins prior) (ts-dual-lut-ready-p prior))
     (ts-dual-lut-ready-p (ts-mp-state-at (* 152 n) pins prior)))
 :hints (("Goal" :induct (ts-midexp-sweep n row pins prior)
    :in-theory (union-theories '((:induction ts-midexp-sweep) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midexp-next-index ts-midexp-clock-count ts-midexp-live-row ts-midexp-next-row
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 152) (j (* 152 (1- n)))))
    :in-theory (union-theories '(natp zp posp (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e binary-*) (:e zp) (:e equal)) (theory 'minimal-theory)))))


(defthmd ts-midexp-the-square-root-and-gain-sweep-supply-the-subsequent-lookup-entry
 (let* ((root (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)) (base (+ 4 pc)))
  (implies (and (natp ell) (ts-ref-x-ram-agrees-p prior ram tape)
       (ts-midkeep-root-window-p pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
       (ts-midslot-entry-p base 0 ell pos limit pins root) (ts-ff-frame-aux-p root) (ts-nc-live-window-p 9728 pins root) (ts-dual-lut-ready-p root))
    (ts-dual-lut-ready-p (ts-mp-state-at 9728 pins root))))
 :hints (("Goal" :use (ts-midkeep-the-physical-layer-root-establishes-the-original-vector-and-program-divisor
    (:instance ts-midframe-the-programs-attention-and-feed-forward-normalization-return-the-trained-word (base (+ 4 pc)) (row 0))
    (:instance ts-midexp-an-idle-lookup-at-the-first-row-is-still-idle-at-the-matrix-entry
       (base (+ 4 pc)) (row 0) (n 64) (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior))))
   :in-theory (union-theories '(ts-midall-entry-p ts-midslot-entry-p ts-midall-at ts-midkeep-inputs-p (:e natp) (:e unsigned-byte-p)
         (:e binary-+) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-midexp-from-the-fifth-layer-normalization-through-the-temperature-one-commit-the-lookup-state-is-derived
 (let* ((root (ts-join-after-root norm-clear norm-squares norm-scale (ts-rad-window-pins norm-read norm-hold norm-issue norm-digits norm-terminal norm-held norm-store) entry))
        (prior (ts-mp-state-at 9728 norm-pins root))
        (pins (nthcdr 9728 norm-pins))
        (rom (acl2::stories260k-fixed-rom))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p entry (ts-fj-layer-state 28 4 pos ram tape) tape)
     (ts-midkeep-root-window-p 59 4 pos pos norm-clear norm-squares norm-scale norm-read norm-hold norm-issue norm-digits norm-terminal norm-held norm-store entry)
     (ts-midslot-entry-p 63 0 4 pos pos norm-pins root)
     (ts-ff-frame-aux-p root) (ts-nc-live-window-p 9728 norm-pins root)
     (ts-dual-lut-ready-p root) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-midall-from-the-fifth-layer-square-sum-through-9728-normalization-clocks-and-sampling-the-netlist-writes-the-trained-token
     (:instance ts-midexp-the-square-root-and-gain-sweep-supply-the-subsequent-lookup-entry (pc 59) (ell 4) (limit pos)
       (ram (ts-fj-layer-state 28 4 pos ram tape)) (prior entry) (pins norm-pins)
       (clear norm-clear) (chunks norm-squares) (scale norm-scale) (read norm-read) (hold norm-hold) (issue norm-issue)
       (digits norm-digits) (terminal norm-terminal) (held norm-held) (store norm-store)))
    :in-theory (union-theories '((:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
