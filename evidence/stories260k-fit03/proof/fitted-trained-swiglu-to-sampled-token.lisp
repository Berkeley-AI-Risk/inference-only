; Connect all trained activation rows and the retained residual to the projection, logits and sampled token on the same fitted run.
(in-package "SV")
(include-book "fitted-trained-swiglu-layer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-fj-layer-state (n ell pos ram tape) (acl2::s14-m1-layer-state n ell pos ram (acl2::stories260k-fixed-rom) tape))
(local (defthmd ts-fj-the-post-swiglu-gate-is-the-next-real-layer-input
 (implies (and (natp probe) (< probe 172))
  (let* ((before (ts-fj-layer-state 38 ell pos ram tape)) (after (ts-fj-layer-state 39 ell pos ram tape))
         (word (ts-fy-model-cell probe ell pos before tape)))
   (and (signed-byte-p 16 word) (equal word (acl2::tp-read (list :gate probe) after (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use ((:instance acl2::s14-feedforward-projections-and-gate-execute-in-order
            (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
          (:instance acl2::s14-real-swiglu-layer-returns-all-172-saturated-activations
            (acl2::q probe) (acl2::ell ell) (acl2::pos pos) (acl2::ram (ts-fj-layer-state 38 ell pos ram tape))
            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-fj-layer-state ts-fy-model-cell) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-fj-gate-words-drive-the-signed-activation
 (implies (signed-byte-p 16 value)
     (let ((w (4vec-concat 16 (loghead 40 value) 0))) (and (unsigned-byte-p 16 w) (equal (logext 16 w) value))))
 :rule-classes nil))
(local (defthmd ts-fj-legal-probe
 (implies (and (natp probe) (< probe 172)) (unsigned-byte-p 8 probe))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-fj-one-fitted-gate-is-the-trained-projection-source
 (implies (and (ts-fz-rows-p 172 0 records prior)
               (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape prior) (natp probe) (< probe 172))
   (ts-pair-source-agrees-p 86 probe (ts-fz-finish 172 records prior) (ts-fj-layer-state 39 ell pos ram tape) tape))
 :hints (("Goal" :use (ts-fj-legal-probe ts-fj-the-post-swiglu-gate-is-the-next-real-layer-input
      (:instance ts-fz-all-172-fitted-gate-outputs-equal-the-complete-trained-swiglu-block (ram (ts-fj-layer-state 38 ell pos ram tape)))
      (:instance ts-gw-the-gate-vector-consumed-by-the-final-projection-is-the-low-sixteen-bits-of-this-bank
        (row probe) (prior (ts-fz-finish 172 records prior)))
      (:instance ts-fj-gate-words-drive-the-signed-activation (value (ts-fy-model-cell probe ell pos (ts-fj-layer-state 38 ell pos ram tape) tape))))
    :in-theory (union-theories '(ts-pair-source-agrees-p (:e ts-pair-gate-p) (:e ts-pr-input-bank) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fj-the-swiglu-execution-establishes-the-entire-input-vector-of-the-trained-output-projection
 (implies (and (ts-fz-rows-p 172 0 records prior) (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape prior))
   (ts-src-input-vector-agrees-p 86 (ts-fz-finish 172 records prior) (ts-fj-layer-state 39 ell pos ram tape) tape))
 :hints (("Goal" :use ((:instance ts-fj-one-fitted-gate-is-the-trained-projection-source
   (probe (ts-src-input-vector-agrees-p-witness 86 (ts-fz-finish 172 records prior) (ts-fj-layer-state 39 ell pos ram tape) tape))))
   :expand ((ts-src-input-vector-agrees-p 86 (ts-fz-finish 172 records prior) (ts-fj-layer-state 39 ell pos ram tape) tape))
   :in-theory (union-theories '((:e ts-pr-columns) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-fj-prefix-program-counter-range
 (let ((offset (loghead 6 i)))
  (implies (< offset 58) (and (unsigned-byte-p 8 (ts-fs-pc offset)) (not (member-equal (ts-fs-pc offset) *ts-ret-x-writers*)))))
 :rule-classes nil))
(local (defthmd ts-fj-prefix-counter-is-not-an-x-writer
 (implies (and (natp i) (< i 58)) (and (unsigned-byte-p 8 (ts-fs-pc i)) (not (member-equal (ts-fs-pc i) *ts-ret-x-writers*))))
 :hints (("Goal" :use (ts-fj-prefix-program-counter-range (:instance acl2::loghead-identity (acl2::size 6) (acl2::i i)))
     :in-theory (e/d (unsigned-byte-p integer-range-p natp) (ts-fs-pc loghead member-equal)) :do-not-induct t))))
(local (defun ts-fj-count (n) (if (zp n) 0 (1+ (ts-fj-count (1- n))))))
(local (defthmd ts-fj-prefix-keeps-the-original-residual-vector
 (implies (and (ts-fs-run-p row pins prior) (natp n) (<= n 58) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-fj-count n) :in-theory (union-theories '((:induction ts-fj-count) ts-mp-state-at zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset (i (1- n)))
            (:instance ts-fj-prefix-counter-is-not-an-x-writer (i (1- n)))
            (:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
      :expand ((ts-mp-state-at n pins prior))
      :in-theory (union-theories '(ts-factor-clock-p ts-mp-env-at natp zp (:e binary-+) (:e integerp) (:e <) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((:free (ps st) (ts-mp-state-at 0 ps st))) :in-theory (e/d (natp zp) (ts-x-word ts-mp-state-at))))))
(local (defthmd ts-fj-division-keeps-the-original-residual-vector
 (implies (and (ts-fl-divider-pins-p pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-row-replay pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior) :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-fl-divider-pins-p endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (p (car pins))))
      :in-theory (union-theories '(ts-row-replay ts-fl-divider-pins-p endp (:e member-equal) (:e unsigned-byte-p) (:e equal))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fj-clipping-keeps-the-original-residual-vector
 (implies (and (ts-fc-window-p n 83 row clips prior) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-mp-state-at n clips prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-fj-count n) :in-theory (union-theories '((:induction ts-fj-count) ts-mp-state-at ts-fc-window-p zp)
           (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (p (nth (1- n) clips)) (prior (ts-mp-state-at (1- n) clips prior))))
     :expand ((ts-fc-window-p n 83 row clips prior) (ts-mp-state-at n clips prior))
     :in-theory (union-theories '(ts-gw-clock-p ts-factor-clock-p ts-mp-env-at zp (:e member-equal) (:e unsigned-byte-p) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fj-a-row-leaves-the-residual-vector-at-its-entry-value
 (implies (and (ts-fz-row-p row rec prior) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-fz-row-out rec prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-fj-prefix-keeps-the-original-residual-vector (n 58) (pins (nth 0 rec)))
    (:instance ts-fj-division-keeps-the-original-residual-vector
      (pins (ts-qn-window-pins (nth 58 (nth 0 rec)) (nth 1 rec) (nth 2 rec) (nth 3 rec) (nth 4 rec))) (prior (ts-mp-state-at 58 (nth 0 rec) prior)))
    (:instance ts-fj-clipping-keeps-the-original-residual-vector (n 8) (clips (nth 5 rec))
      (prior (ts-fy-preclip (nth 0 rec) (nth 1 rec) (nth 2 rec) (nth 3 rec) (nth 4 rec) prior))))
    :in-theory (union-theories '(ts-fz-row-p ts-fz-row-out ts-fy-row-window-p ts-fy-preclip (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fj-the-entire-swiglu-loop-preserves-every-original-residual-input
 (implies (and (ts-fz-rows-p n row records prior) (unsigned-byte-p 6 probe))
  (equal (ts-x-word probe (ts-fz-finish n records prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-fz-rows-p n row records prior)
     :in-theory (union-theories '((:induction ts-fz-rows-p) ts-fz-rows-p ts-fz-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fj-a-row-leaves-the-residual-vector-at-its-entry-value (rec (car records))))
     :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fj-the-trained-swiglu-block-never-addresses-the-residual-bank-for-writing
 (acl2::s14-body-does-not-write-bank (cadr (acl2::s14-swiglu-block ell pos)) :x)
 :hints (("Goal" :in-theory (enable acl2::s14-swiglu-block acl2::tp-layer acl2::tp-rms acl2::tp-attend acl2::tp-project acl2::tp-rope acl2::tp-block acl2::s14-body-does-not-write-bank)))))
(local (defthmd ts-fj-the-reference-swiglu-leaves-every-residual-coordinate-unchanged
 (equal (acl2::tp-read (list :x probe) (ts-fj-layer-state 39 ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
        (acl2::tp-read (list :x probe) (ts-fj-layer-state 38 ell pos ram tape) (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use (ts-fj-the-trained-swiglu-block-never-addresses-the-residual-bank-for-writing
    (:instance acl2::s14-any-unwritten-array-survives-an-entire-m1-block
      (acl2::block (acl2::s14-swiglu-block ell pos)) (acl2::n (acl2::tp-count (acl2::s14-swiglu-block ell pos)))
      (acl2::addr (list :x probe)) (acl2::ram (ts-fj-layer-state 38 ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
    (:instance acl2::s14-feedforward-projections-and-gate-execute-in-order
            (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-fj-layer-state car-cons cdr-cons (:e member-equal) (:e consp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fj-the-original-residual-and-completed-gates-supply-both-inputs-to-the-last-projection
 (let ((before (ts-fj-layer-state 38 ell pos ram tape)) (out (ts-fj-layer-state 39 ell pos ram tape))
       (after (ts-fz-finish 172 gates prior)))
   (implies (and (ts-fz-rows-p 172 0 gates prior) (ts-fz-inputs-p 172 0 before tape prior) (ts-ref-x-ram-agrees-p prior before tape))
      (and (ts-src-input-vector-agrees-p 86 after out tape) (ts-ref-x-ram-agrees-p after out tape))))
 :hints (("Goal" :use ((:instance ts-fj-the-swiglu-execution-establishes-the-entire-input-vector-of-the-trained-output-projection (records gates))
     (:instance ts-fj-the-entire-swiglu-loop-preserves-every-original-residual-input (n 172) (row 0) (records gates)
       (probe (ts-ref-x-ram-agrees-p-witness (ts-fz-finish 172 gates prior) (ts-fj-layer-state 39 ell pos ram tape) tape)))
     (:instance ts-ref-x-ram-agrees-p-necc (ram (ts-fj-layer-state 38 ell pos ram tape))
       (probe (ts-ref-x-ram-agrees-p-witness (ts-fz-finish 172 gates prior) (ts-fj-layer-state 39 ell pos ram tape) tape)))
     (:instance ts-fj-the-reference-swiglu-leaves-every-residual-coordinate-unchanged
       (probe (ts-ref-x-ram-agrees-p-witness (ts-fz-finish 172 gates prior) (ts-fj-layer-state 39 ell pos ram tape) tape))))
   :expand ((ts-ref-x-ram-agrees-p (ts-fz-finish 172 gates prior) (ts-fj-layer-state 39 ell pos ram tape) tape))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-fj-the-fifth-layer-swiglu-through-sampling-commits-the-trained-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (entry (ts-fj-layer-state 38 4 pos ram tape))
        (before (ts-fj-layer-state 39 4 pos ram tape)) (activated (ts-fz-finish 172 gates prior))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-fz-rows-p 172 0 gates prior) (ts-fz-inputs-p 172 0 entry tape prior)
     (ts-ref-x-ram-agrees-p prior entry tape) (ts-fp-safe-p activated)
     (ts-mc-aligned-p 84 0 0 0 4 pos pos
        (ts-qn-env (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records (nth 0 clear))))) activated))
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-fj-the-original-residual-and-completed-gates-supply-both-inputs-to-the-last-projection (ell 4))
       (:instance ts-pe-the-final-trained-output-projection-through-sampling-commits-the-reference-token (prior (ts-fz-finish 172 gates prior))))
    :in-theory (union-theories '(ts-fj-layer-state) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
