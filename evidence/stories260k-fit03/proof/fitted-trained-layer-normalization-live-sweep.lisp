; Trace the 64 gain rows from the original layer vector into the trained matrix and sampled commit.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-live-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-midall-records (n pins)
 (if (zp n) nil (cons (ts-midflat-record pins) (ts-midall-records (1- n) (nthcdr 152 pins)))))
(local (defun ts-midall-induct (n row pins prior)
 (if (zp n) (list row pins prior) (ts-midall-induct (1- n) (1+ row) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior)))))
(local (defthmd ts-midall-clock-count
 (implies (posp n)
  (and (natp (* 152 n)) (<= 152 (* 152 n)) (natp (1- n)) (natp (* 152 (1- n))) (equal (+ 152 (* 152 (1- n))) (* 152 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-midall-live-row
 (implies (and (posp n) (ts-nc-live-window-p (* 152 n) pins prior))
  (and (ts-nc-live-window-p 152 pins prior)
       (ts-nc-live-window-p (* 152 (1- n)) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midall-clock-count
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 152 n)) (i 152))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 152) (n (* 152 (1- n)))))
   :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-step-state
 (equal (ts-row-replay (ts-midframe-pins (ts-midflat-record pins)) prior) (ts-mp-state-at 152 pins prior))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 152) (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-midflat-the-row-record-replays-exactly-its-152-consecutive-original-pin-samples
          (:e zp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midall-replaying-the-row-records-is-replaying-the-original-clock-history
 (implies (natp n) (equal (ts-row-replay (ts-midframe-history-pins (ts-midall-records n pins)) prior)
                     (ts-mp-state-at (* 152 n) pins prior)))
 :hints (("Goal" :induct (ts-midall-induct n 0 pins prior)
    :in-theory (union-theories '((:induction ts-midall-induct) ts-midall-records ts-midframe-history-pins ts-midall-step-state
      ts-head-logit-replay-of-appended-history natp posp zp atom endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
       (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midall-clock-count (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 152) (j (* 152 (1- n)))))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior) (ts-row-replay nil prior))
   :in-theory (union-theories '(ts-midall-records ts-midframe-history-pins natp zp atom endp (:e zp) (:e binary-*) (:e consp) (:e equal))
        (theory 'minimal-theory)))))

(defun ts-midall-at (base row ell pos limit env)
 (if (equal row 64) (ts-matrix-aligned-p (+ base 4) 0 0 0 ell pos limit env)
     (ts-midslot-aligned-p base 0 row ell pos limit env)))
(defun ts-midall-entry-p (base row ell pos limit ram tape pins prior)
 (and (ts-midclock-domain base 0 ell pos limit) (ts-midall-at base row ell pos limit (ts-mp-env-at 0 pins prior))
   (ts-ff-frame-aux-p prior) (ts-midkeep-inputs-p ram tape prior) (posp (ts-ret-den-value prior))))
(local (defthmd ts-midall-end-coordinate
 (implies (and (member-equal base '(6 63)) (unsigned-byte-p 6 row))
   (iff (ts-midslot-aligned-p base 152 row ell pos limit env) (ts-midall-at base (1+ row) ell pos limit env)))
 :hints (("Goal" :cases ((equal row 63))
    :in-theory (union-theories '(ts-midslot-aligned-p ts-midall-at ts-midslot-coordinate ts-midclock-coordinate
       (:e ts-midslot-phase) (:e ts-midslot-age) (:e ts-midclock-length) ts-matrix-aligned-p ts-matrix-coordinate unsigned-byte-p integer-range-p
       acl2::unicity-of-0 fix commutativity-of-+ member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e acl2-numberp) (:e natp) (:e <) (:e integerp) (:e binary-+) (:e equal) (:e expt)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-legal-entry
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior))
   (ts-midlive-entry-p base row ell pos limit pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-midall-entry-p ts-midlive-entry-p ts-midslot-entry-p ts-midkeep-inputs-p ts-midall-at ts-midclock-domain unsigned-byte-p
       integer-range-p (:e expt) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-new-row
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior)
       (ts-nc-live-window-p 152 pins prior))
   (and (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior)
     (ts-midall-entry-p base (1+ row) ell pos limit ram tape (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midall-legal-entry
    ts-midlive-the-live-row-establishes-all-the-controls-and-retains-the-next-entry-registers
    (:instance ts-midlive-a-single-live-row-starting-on-its-original-inputs-writes-the-trained-value-without-assuming-engine-contacts (probe 0))
    (:instance ts-midall-end-coordinate (env (ts-mp-env-at 152 pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0) (k 152)))
   :in-theory (union-theories '(ts-midall-entry-p ts-midclock-domain ts-midkeep-inputs-p (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-index
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
   (and (unsigned-byte-p 6 row) (natp (1+ row)) (natp (1- n)) (equal (+ (1+ row) (1- n)) (+ row n)) (<= (+ (1+ row) (1- n)) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(defthmd ts-midall-one-entry-supplies-all-subsequent-normalization-rows-and-the-matrix-entry-at-the-end
 (implies (and (natp row) (natp n) (<= (+ row n) 64) (ts-midall-entry-p base row ell pos limit ram tape pins prior)
               (ts-nc-live-window-p (* 152 n) pins prior))
  (and (ts-midkeep-clock-history-p n row (ts-midall-records n pins) base ell prior)
       (ts-midall-at base (+ row n) ell pos limit (ts-mp-env-at (* 152 n) pins prior))
       (ts-ff-frame-aux-p (ts-mp-state-at (* 152 n) pins prior))))
 :hints (("Goal" :induct (ts-midall-induct n row pins prior)
     :in-theory (union-theories '((:induction ts-midall-induct) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midall-index ts-midall-clock-count ts-midall-live-row ts-midall-new-row
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 152) (j (* 152 (1- n))))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 152) (j (* 152 (1- n)))))
   :in-theory (union-theories '(ts-midall-records ts-midkeep-clock-history-p ts-midall-step-state posp natp zp endp
       car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(ts-midall-entry-p ts-midall-records ts-midkeep-clock-history-p natp zp endp
      commutativity-of-+ acl2::unicity-of-0 fix (:e binary-*) (:e zp) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-midall-the-original-sum-of-squares-and-one-gain-entry-supply-all-9728-matrix-input-clocks
 (let* ((root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (root (ts-join-after-root clear chunks scale root-pins prior)) (base (+ 4 pc)) (after (ts-mp-state-at 9728 pins root))
        (next (ts-mp-env-at 0 (nthcdr 9728 pins) after)) (model (ts-midframe-program base ell pos ram tape)))
  (implies (and (natp ell) (ts-ref-x-ram-agrees-p prior ram tape)
       (ts-midkeep-root-window-p pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
       (ts-midslot-entry-p base 0 ell pos limit pins root) (ts-ff-frame-aux-p root) (ts-nc-live-window-p 9728 pins root))
    (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
         (ts-matrix-aligned-p (+ base 4) 0 0 0 ell pos limit next) (ts-ff-frame-aux-p after))))
 :hints (("Goal" :use (ts-midkeep-the-physical-layer-root-establishes-the-original-vector-and-program-divisor
    (:instance ts-midframe-the-programs-attention-and-feed-forward-normalization-return-the-trained-word (base (+ 4 pc)) (row 0))
    (:instance ts-midall-one-entry-supplies-all-subsequent-normalization-rows-and-the-matrix-entry-at-the-end
       (base (+ 4 pc)) (row 0) (n 64) (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-midkeep-the-complete-layer-normalization-generates-all-matrix-inputs-and-retains-the-original-residual (records (ts-midall-records 64 pins)))
    (:instance ts-midall-replaying-the-row-records-is-replaying-the-original-clock-history (n 64)
       (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 9728) (j 0)
      (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior))))
   :in-theory (union-theories '(ts-midall-entry-p ts-midslot-entry-p ts-midall-at ts-midkeep-inputs-p (:e natp) (:e unsigned-byte-p)
         (:e binary-+) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midall-real-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 32 plan) (append (take 28 plan) (acl2::tp-rms :fn :x 64 ell pos)))))))
(local (defthmd ts-midall-layer-cuts
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-midframe-program 63 ell pos (ts-fj-layer-state 28 ell pos ram tape) tape) (ts-fj-layer-state 32 ell pos ram tape)))
 :hints (("Goal" :in-theory (e/d (ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-midall-real-plan-cuts
      acl2::s14-splitting-a-reference-plan-preserves-execution)
       (acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))
(defthmd ts-midall-from-the-fifth-layer-square-sum-through-9728-normalization-clocks-and-sampling-the-netlist-writes-the-trained-token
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
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-midall-the-original-sum-of-squares-and-one-gain-entry-supply-all-9728-matrix-input-clocks
       (pc 59) (ell 4) (limit pos) (ram (ts-fj-layer-state 28 4 pos ram tape)) (prior entry) (pins norm-pins)
       (clear norm-clear) (chunks norm-squares) (scale norm-scale) (read norm-read) (hold norm-hold) (issue norm-issue)
       (digits norm-digits) (terminal norm-terminal) (held norm-held) (store norm-store))
      (:instance ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token
        (prior (ts-mp-state-at 9728 norm-pins (ts-join-after-root norm-clear norm-squares norm-scale (ts-rad-window-pins norm-read norm-hold norm-issue norm-digits norm-terminal norm-held norm-store) entry))) (pins (nthcdr 9728 norm-pins))))
    :in-theory (union-theories '(ts-midall-layer-cuts (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
