; Reconstruct the physical clocks from gate clear to draw and use the same reset and command history to determine the sampled tape write.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-gain-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-history-first-state
 (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-history-replay-clocks
 (implies (natp n) (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
  :in-theory (union-theories '(ts-history-first-state acl2::unicity-of-0 natp fix (:e natp)) (theory 'minimal-theory))))))
(defun ts-history-windows (n chunks)
 (if (zp n) nil
  (append (ts-fb-ticks 8 0 (car chunks)) (ts-history-windows (1- n) (cdr chunks)))))
(defthmd ts-history-clear-and-multiply-windows-replay-exactly-the-consumed-inputs
 (equal (ts-row-replay (ts-history-windows n chunks) prior) (ts-sscan-finish n chunks prior))
 :hints (("Goal" :induct (ts-sscan-finish n chunks prior)
   :in-theory (union-theories '((:induction ts-sscan-finish) ts-sscan-finish ts-history-windows ts-head-logit-replay-of-appended-history
      ts-history-replay-clocks ts-row-replay zp endp (:e endp) (:e natp) (:e equal)) (theory 'minimal-theory)))))
(local (defthmd ts-history-pair-count
 (equal (len (acl2::s14-project-terms n j w src ell row ram rom tape)) (nfix n))
 :hints (("Goal" :induct (acl2::s14-project-terms n j w src ell row ram rom tape) :in-theory (e/d (acl2::s14-project-terms len nfix zp) (acl2::tp-read))))))
(local (defthm ts-history-unit-count
 (implies (natp n) (and (not (zp (1+ n))) (equal (+ -1 (+ 1 n)) n)))
 :rule-classes nil :hints (("Goal" :in-theory (enable zp natp)))))
(local (defthmd ts-history-next-window
 (implies (natp n) (equal (ts-sscan-finish (1+ n) chunks prior)
          (ts-sscan-finish n (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
 :hints (("Goal" :use (ts-history-unit-count) :expand ((ts-sscan-finish (1+ n) chunks prior)) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-history-weighted-windows
 (equal (ts-wd-after pairs chunks prior) (ts-sscan-finish (len pairs) chunks prior))
 :hints (("Goal" :induct (ts-wd-after pairs chunks prior)
   :in-theory (union-theories '((:induction ts-wd-after) ts-wd-after ts-history-next-window ts-sscan-finish len zp endp
     (:t len) natp (:e endp) (:e zp) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-history-next-window (n (len (cdr pairs)))))
     :expand ((len pairs) (ts-wd-after pairs chunks prior))
     :in-theory (union-theories '(endp natp (:t len)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-history-dot-row
 (equal (ts-wv-row-after pc ell row ram tape chunks prior)
   (ts-sscan-finish (ts-pr-columns pc) chunks prior))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-row-after ts-wd-trained-pairs ts-history-pair-count ts-history-weighted-windows
   ts-pr-columns (:e nfix)) (theory 'minimal-theory))))))
(defun ts-history-dot-rows (n columns rows)
 (if (zp n) nil (append (ts-history-windows columns (car rows)) (ts-history-dot-rows (1- n) columns (cdr rows)))))
(defthmd ts-history-matrix-rows-replay-on-the-original-inputs-independent-of-the-numerical-operands
 (equal (ts-row-replay (ts-history-dot-rows n (ts-pr-columns pc) rows) prior)
        (ts-wv-after n row pc ell ram tape rows prior))
 :hints (("Goal" :induct (ts-wv-after n row pc ell ram tape rows prior)
   :in-theory (union-theories '((:induction ts-wv-after) ts-wv-after ts-history-dot-rows ts-head-logit-replay-of-appended-history
      ts-history-clear-and-multiply-windows-replay-exactly-the-consumed-inputs ts-history-dot-row ts-row-replay zp endp (:e endp) (:e equal)) (theory 'minimal-theory)))))


(defun ts-history-scaling-row (rec)
 (append (ts-pr-division-pins (nth 0 rec) (nth 1 rec) (nth 2 rec) (nth 3 rec) (nth 4 rec) (nth 5 rec) (nth 6 rec))
         (ts-fb-ticks 8 0 (nth 7 rec))))
(defun ts-history-residual-row (rec)
 (append (ts-fb-ticks 8 0 (car rec)) (ts-fb-ticks 8 0 (cadr rec))))
(defun ts-history-gain-row (rec)
 (append (ts-nw-prep (car rec)) (cadr rec)))
(defun ts-history-row-inputs (kind n records)
 (if (zp n) nil
  (append (case kind (:scale (ts-history-scaling-row (car records))) (:residual (ts-history-residual-row (car records)))
              (otherwise (ts-history-gain-row (car records))))
         (ts-history-row-inputs kind (1- n) (cdr records)))))
(local (defthmd ts-history-one-scaling-row
 (equal (ts-row-replay (ts-history-scaling-row rec) prior) (ts-pr-run-record rec prior))
 :hints (("Goal" :in-theory (union-theories '(ts-history-scaling-row ts-pr-run-record ts-pr-finish-row
       ts-head-logit-replay-of-appended-history ts-history-replay-clocks (:e natp)) (theory 'minimal-theory))))))
(local (defthmd ts-history-one-residual-row
 (equal (ts-row-replay (ts-history-residual-row rec) prior) (ts-ap-after-row (car rec) (cadr rec) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-history-residual-row ts-ap-after-row
       ts-head-logit-replay-of-appended-history ts-history-replay-clocks (:e natp)) (theory 'minimal-theory))))))
(local (defthmd ts-history-one-gain-row
 (equal (ts-row-replay (ts-history-gain-row rec) prior) (ts-nw-next rec prior))
 :hints (("Goal" :in-theory (union-theories '(ts-history-gain-row ts-nw-next ts-frame-next-row
       ts-head-logit-replay-of-appended-history) (theory 'minimal-theory))))))
(defthmd ts-history-the-scaling-rows-replay-the-selected-input-clocks
 (equal (ts-row-replay (ts-history-row-inputs :scale n records) prior) (ts-pr-after n records prior))
 :hints (("Goal" :induct (ts-pr-after n records prior)
   :in-theory (union-theories '((:induction ts-pr-after) ts-pr-after ts-history-row-inputs ts-history-one-scaling-row
      ts-head-logit-replay-of-appended-history ts-row-replay endp zp (:e eql) (:e endp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-history-the-residual-rows-replay-the-selected-input-clocks
 (equal (ts-row-replay (ts-history-row-inputs :residual n records) prior) (ts-pv-after n records prior))
 :hints (("Goal" :induct (ts-pv-after n records prior)
   :in-theory (union-theories '((:induction ts-pv-after) ts-pv-after ts-history-row-inputs ts-history-one-residual-row
      ts-head-logit-replay-of-appended-history ts-row-replay endp zp (:e eql) (:e endp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-history-the-gain-rows-replay-the-selected-input-clocks
 (equal (ts-row-replay (ts-history-row-inputs :gain n records) prior) (ts-ret-after n records prior))
 :hints (("Goal" :induct (ts-ret-after n records prior)
   :in-theory (union-theories '((:induction ts-ret-after) ts-ret-after ts-history-row-inputs ts-history-one-gain-row
      ts-head-logit-replay-of-appended-history ts-row-replay endp zp (:e eql) (:e endp) (:e equal)) (theory 'minimal-theory)))))
(defun ts-history-gate-to-head (pins zeros rows scales records clear chunks scale root-pins gains)
 (append (ts-fb-ticks 258688 0 pins) (ts-history-windows 64 zeros) (ts-history-dot-rows 64 172 rows)
         (ts-history-row-inputs :scale 64 scales) (ts-history-row-inputs :residual 64 records)
         (ts-fb-ticks 8 0 clear) (ts-history-windows 64 chunks) (ts-fb-ticks 8 0 scale) root-pins (ts-history-row-inputs :gain 64 gains)))
(defthmd ts-history-replaying-the-full-suffix-from-the-gate-clear-reaches-the-real-vocabulary-entry
 (let* ((activated (ts-mp-state-at 258688 pins prior)) (cleared (ts-sscan-finish 64 zeros activated))
        (products (ts-wv-after 64 0 86 4 before tape rows cleared)) (scaled (ts-pr-after 64 scales products))
        (after (ts-pv-after 64 records scaled)) (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after))))
    (equal (ts-row-replay (ts-history-gate-to-head pins zeros rows scales records clear chunks scale root-pins gains) prior) frame))
 :hints (("Goal" :use ((:instance ts-history-matrix-rows-replay-on-the-original-inputs-independent-of-the-numerical-operands
      (n 64) (pc 86) (ell 4) (row 0) (ram before) (prior (ts-sscan-finish 64 zeros (ts-mp-state-at 258688 pins prior)))))
  :in-theory (union-theories '(ts-history-gate-to-head ts-clear-root-entry ts-clear-scan-end ts-join-after-root
     ts-head-logit-replay-of-appended-history ts-history-replay-clocks ts-history-clear-and-multiply-windows-replay-exactly-the-consumed-inputs
     ts-history-the-scaling-rows-replay-the-selected-input-clocks ts-history-the-residual-rows-replay-the-selected-input-clocks
     ts-history-the-gain-rows-replay-the-selected-input-clocks (:e ts-pr-columns) (:e natp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(defun ts-history-words-from-reset (pins start)
 (ts-packet-generator-words (cadr (ts-link-from-reset (ts-link-core-rows pins start)))))
(defthmd ts-history-the-serial-protocol-recovers-the-draw-words-from-the-entire-reset-prefix
 (let* ((start (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay before-frame start))
        (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
   (implies (and (bitp first-rx) (ts-link-core-history-p pins start) (<= 262144 (len head-pins)) (<= 2048 (len mass-pins)))
     (and (equal words (ts-history-words-from-reset pins start)) (ts-rng-words-p words))))
 :hints (("Goal" :use (ts-rng-the-draw-words-come-from-the-earlier-reset-and-action-history
    (:instance ts-link-every-physical-seed-action-and-wire-bit-follow-the-independent-protocol (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)))
    (:instance ts-link-independent-protocol-gives-the-wire-and-service-rows-after-reset (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)))
    (:instance ts-uart-reset-and-serial-bits-supply-the-decoded-command-bytes (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)))
    (:instance ts-parser-reset-and-interface-history-determine-the-decoder-types (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)))
    (:instance ts-settings-reset-history-supplies-defined-actions-from-received-bytes (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))))
   :in-theory (union-theories '(ts-history-words-from-reset ts-rng-from-default ts-packet-generator-words) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defund ts-history-sampler-clocks-p (clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins)
  (let* ((head-start (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins head-start))
         (mass-start (ts-head-arithmetic-slot-state 262144 head-pins head-start))
         (draw (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after (ts-cdf-draw-entry clears head-pins frame
           mass-pins) (list rst rx)))))
    (and (equal (svex-eval (ts-control-phase-form) first) 0)
         (<= 2048 (len mass-pins)) (ts-head-clock-uncanceled-window-p mass-pins mass-start 0)
         (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
         (equal (svex-eval (ts-control-cancel-form) draw) 0)
         (equal (svex-eval (ts-control-cancel-form) rotate) 0)
         (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins
           (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx) 0)
         (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins
           (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins) 0))))
(local (defthmd ts-history-two-draw-words-supply-the-sampler-clock-widths
 (implies (and (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins)
    (ts-rng-words-p (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
 :hints (("Goal" :in-theory (union-theories '(ts-history-sampler-clocks-p ts-rng-words-p ts-cdf-generator-words ts-join-sampling-clocks-p
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-history-vocabulary-and-mass-lengths
 (implies (and (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store prior gains clears head-pins)
    (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (<= 262144 (len head-pins)) (<= 2048 (len mass-pins))))
 :hints (("Goal" :in-theory (union-theories '(ts-pc-head-clock-trace-p ts-join-score-clocks-p ts-history-sampler-clocks-p (:e <)) (theory 'minimal-theory))))))


(defthmd ts-history-from-reset-the-protocol-draw-and-trained-logits-determine-the-fitted-tape-write
 (let* ((start (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay before-gate start))
        (rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (before-frame (append before-gate (ts-history-gate-to-head pins zeros rows scales records clear chunks scale root-pins gains)))
        (history (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
        (words (ts-history-words-from-reset history start))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (bitp first-rx) (ts-link-core-history-p history start) (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (ts-tx-observed-wire history start) (car (ts-link-from-reset (ts-link-core-rows history start))))
        (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (
    (:instance ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token (prior
         (ts-row-replay before-gate (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-history-replaying-the-full-suffix-from-the-gate-clear-reaches-the-real-vocabulary-entry
       (root-pins (ts-rad-window-pins read hold issue digits terminal held store)) (prior (ts-row-replay before-gate
            (ts-row-state-after powerup (list 0 first-rx)))) (before (ts-fj-layer-state 39 4 pos ram tape)))
    (:instance ts-history-vocabulary-and-mass-lengths (prior (ts-pv-after 64 records (ts-pr-after 64 scales (ts-wv-after 64 0 86 4
         (ts-fj-layer-state 39 4 pos ram tape) tape rows (ts-sscan-finish 64 zeros (ts-mp-state-at 258688 pins (ts-row-replay
         before-gate (ts-row-state-after powerup (list 0 first-rx))))))) )) (frame (ts-ret-after 64 gains (ts-join-after-root clear
         chunks scale (ts-rad-window-pins read hold issue digits terminal held store) (ts-pv-after 64 records (ts-pr-after 64 scales
         (ts-wv-after 64 0 86 4 (ts-fj-layer-state 39 4 pos ram tape) tape rows (ts-sscan-finish 64 zeros (ts-mp-state-at 258688 pins
         (ts-row-replay before-gate (ts-row-state-after powerup (list 0 first-rx))))))) )))))
    (:instance ts-history-two-draw-words-supply-the-sampler-clock-widths (frame (ts-ret-after 64 gains (ts-join-after-root clear
         chunks scale (ts-rad-window-pins read hold issue digits terminal held store) (ts-pv-after 64 records (ts-pr-after 64 scales
         (ts-wv-after 64 0 86 4 (ts-fj-layer-state 39 4 pos ram tape) tape rows (ts-sscan-finish 64 zeros (ts-mp-state-at 258688 pins
         (ts-row-replay before-gate (ts-row-state-after powerup (list 0 first-rx))))))) )))))
    (:instance ts-history-the-serial-protocol-recovers-the-draw-words-from-the-entire-reset-prefix (before-frame (append before-gate
         (ts-history-gate-to-head pins zeros rows scales records clear chunks scale (ts-rad-window-pins read hold issue digits
         terminal held store) gains))))
    (:instance ts-link-every-physical-seed-action-and-wire-bit-follow-the-independent-protocol (pins (ts-rng-observed-history-to-draw
         (append before-gate (ts-history-gate-to-head pins zeros rows scales records clear chunks scale (ts-rad-window-pins read hold
         issue digits terminal held store) gains)) clears head-pins mass-pins))))
  :in-theory (union-theories '(ts-head-logit-replay-of-appended-history) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
