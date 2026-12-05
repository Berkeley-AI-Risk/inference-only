; Retain the lookup readiness needed to enter the next fitted layer.
(in-package "SV")
(include-book "fitted-trained-layer-complete-execution" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defthmd ts-lcache-geometry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp ell) (natp pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rwalk-domain
     acl2::unsigned-byte-p-forward natp (:e member-equal) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lfront-clock-lengths
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (ts-midrms-domain 59 ell pos limit)
       (natp (ts-awalk-span pos)) (natp (ts-scale-span pos)) (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))
       (natp (ts-lprob-layer-span pos)) (natp (ts-latt-clock-span pos)) (natp (ts-lfront-output-clock pos)) (natp (ts-lfront-layer-clock pos))
       (<= (+ (ts-awalk-span pos) (ts-scale-span pos)) (ts-lprob-layer-span pos))
       (<= (ts-lprob-layer-span pos) (ts-latt-clock-span pos))
       (<= (ts-awalk-span pos) (ts-latt-clock-span pos)) (<= (+ (ts-awalk-span pos) (ts-scale-span pos)) (ts-latt-clock-span pos))
       (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :use (ts-lcache-geometry)
  :in-theory (e/d (ts-lfront-output-clock ts-lfront-layer-clock ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span
       ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span ts-rwalk-domain ts-midrms-domain natp unsigned-byte-p integer-range-p)
       (ts-lcache-origin-p))))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lready-bit-to-width
  (implies (bitp b) (unsigned-byte-p 1 b))
  :hints (("Goal" :in-theory (enable bitp)))))

(local (defthmd ts-lready-cycle-84-has-no-lookup-retire
 (not (ts-exp-cursor-at-p 2 (list 1 0 84 0 0 0 0 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-cursor-at-p nth car-cons cdr-cons
   (:e zp) (:e endp) (:e car) (:e cdr) (:e binary-+) (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lready-activation-end-has-an-idle-lookup
 (implies (ts-fk-aligned-p 192 171 ell pos limit (ts-qn-env q prior))
    (ts-dual-lut-ready-p prior))
 :hints (("Goal" :use (ts-lready-cycle-84-has-no-lookup-retire (:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p q)))
   :in-theory (union-theories '(ts-fk-aligned-p ts-fk-coordinate ts-exp-matches-p ts-exp-state-ready-p
       ts-dual-lut-idle ts-lready-bit-to-width (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lready-all-172-activation-rows-finish-with-an-idle-lookup
 (implies (and (ts-fi-entry-p 0 ell pos limit pins prior) (ts-nc-live-window-p 33024 pins prior)
               (ts-fz-inputs-p 172 0 ram tape prior))
  (ts-dual-lut-ready-p (ts-mp-state-at 33024 pins prior)))
 :hints (("Goal" :use (
  (:instance ts-fi-a-single-entry-determines-the-control-and-arithmetic-history-of-every-activation-row (n 172) (row 0) (q nil))
  (:instance ts-lready-activation-end-has-an-idle-lookup (prior (ts-mp-state-at 33024 pins prior)) (q nil)))
   :in-theory (union-theories '(ts-fi-range-p (:e natp) (:e posp) (:e binary-*) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-layerend-boundaries
 (and (equal (ts-outwalk-coordinate 86 97280 ell pos limit) (ts-resrow-coordinate 88 0 ell pos limit))
      (equal (ts-layerend-coordinate 98304 ell pos limit) (ts-pc-coordinate 89 8 63 ell pos limit))
      (equal (ts-layerend-coordinate 0 ell pos limit) (ts-mc-coordinate 84 0 0 0 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-outwalk-coordinate ts-resrow-coordinate ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
       ts-layerend-coordinate ts-mc-coordinate (:e ts-outwalk-site) (:e ts-outwalk-age) (:e ts-outwalk-row) (:e ts-outwalk-column)
       (:e ts-resrow-pc) (:e member-equal) (:e loghead) (:e logtail) (:e binary-+) (:e unary--) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-lready-last-projection-input-entry
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env p prior)) (ts-fp-safe-p prior))
   (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) p prior))
 :hints (("Goal" :use (ts-layerend-boundaries (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p p)))
   :in-theory (union-theories '(ts-tailroot-state-p ts-mc-aligned-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ing-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ing-cursor-meets-the-input-type
 (implies (and (ts-midexp-cursor (ts-body-state env)) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env))))
 :hints (("Goal" :use (ts-ing-cursor-fields ts-engine-op-is-the-program-opcode)
    :in-theory (union-theories '(ts-midexp-cursor ts-engine-op ts-exp-inputs-ready-p ts-exp-numeric-issue-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lready-projection-clock-is-no-exponential-issue
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 98304 pins prior) (natp i) (< i 98304)
               (ts-dual-lut-ready-p (ts-mp-state-at i pins prior)))
  (ts-dual-lut-ready-p (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :use (
    (:instance ts-layerend-every-projection-and-residual-clock-follows-the-trained-layer-for-any-position)
    (:instance ts-layerend-one-entry-determines-both-engines-through-the-complete-projection-and-residual (n i))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 98304))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 98304) (i (1+ i)))
    (:instance ts-ing-cursor-meets-the-input-type (env (ts-mp-env-at i pins prior)))
    (:instance ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle
       (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (union-theories '(ts-outwalk-clock-p ts-tailroot-state-p ts-mp-env-at
      natp posp zp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-lready-count (n) (if (zp n) 0 (1+ (ts-lready-count (1- n))))))
(local (defthmd ts-lready-stays-idle-through-final-projection-and-residual
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 98304 pins prior) (natp n) (<= n 98304)
               (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-lready-count n)
    :in-theory (union-theories '((:induction ts-lready-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-lready-projection-clock-is-no-exponential-issue (i (1- n))))
    :expand ((ts-mp-state-at n pins prior))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-lready-the-last-projection-and-residual-leave-the-lookup-ready-for-the-next-layer
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-nc-live-window-p 98304 pins prior)
               (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env (nth 0 pins) prior))
               (ts-fp-safe-p prior) (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-mp-state-at 98304 pins prior)))
 :hints (("Goal" :use ((:instance ts-lready-last-projection-input-entry (p (nth 0 pins)))
    (:instance ts-lready-stays-idle-through-final-projection-and-residual (n 98304)))
   :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailgate-activation-entry
 (implies (and (ts-fk-site-p 0 ell pos limit)
       (ts-matrix-aligned-p 75 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-exp-matches-p (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (ts-fi-entry-p 0 ell pos limit pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-fi-entry-p ts-fk-start-p ts-fk-aligned-p ts-fk-coordinate ts-matrix-aligned-p ts-matrix-coordinate
       ts-ff-frame-aux-p ts-mp-env-at ts-ff-frame-the-sum-operand-reads-only-the-starting-register
       ts-fp-the-safe-flag-predicate-reads-only-prior-registers (:e ts-fk-age) (:e ts-fk-pc)
       (:e zp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailgate-sites
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (natp ell) (ts-matrix-site-p 68 0 0 ell pos limit) (ts-fk-site-p 0 ell pos limit)))
 :hints (("Goal" :in-theory (enable ts-midrms-domain ts-matrix-site-p ts-matrix-columns ts-matrix-row-count ts-fk-site-p unsigned-byte-p integer-range-p)))))
(defthmd ts-lready-the-gate-projections-and-activations-finish-with-an-idle-lookup
 (let ((input (ts-fj-layer-state 32 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 258688 pins prior)
       (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape))
    (ts-dual-lut-ready-p (ts-mp-state-at 258688 pins prior))))
 :hints (("Goal" :use (ts-tailgate-sites
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 258688) (i 225664))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 225664) (n 33024))
     ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
     ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear
     (:instance ts-tailgate-activation-entry (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior)))
     (:instance ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual
       (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))))
     (:instance ts-lready-all-172-activation-rows-finish-with-an-idle-lookup
       (ram (ts-fj-layer-state 38 ell pos ram tape)) (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e <) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailgate-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 32 plan) (append (take 28 plan) (acl2::tp-rms :fn :x 64 ell pos)))))))
(local (defthmd ts-tailgate-layer-cuts
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-midframe-program 63 ell pos (ts-fj-layer-state 28 ell pos ram tape) tape) (ts-fj-layer-state 32 ell pos ram tape)))
 :hints (("Goal" :in-theory (e/d (ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-tailgate-plan-cuts
      acl2::s14-splitting-a-reference-plan-preserves-execution)
       (acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))

(defthmd ts-lready-the-feedforward-normalization-through-activation-ends-with-an-idle-lookup
 (implies (and (ts-midrms-domain 59 ell pos limit) (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 269072 pins prior) (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 28 ell pos ram tape) tape)
       (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (ts-dual-lut-ready-p (ts-mp-state-at 269072 pins prior)))
 :hints (("Goal" :use (ts-tailgate-layer-cuts
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 656))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 10384))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 258688))
      (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations
         (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear (pc 59))
      (:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual
          (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-lready-the-gate-projections-and-activations-finish-with-an-idle-lookup
          (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior))))
   :in-theory (union-theories '(ts-sumlatch-run-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e <) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailgate-projection-domains
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (ts-ds-domain 55 0 ell pos limit) (ts-resrow-domain 57 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-ds-domain ts-resrow-domain ts-pc-site-p
       (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-lready-the-attention-residual-through-activation-ends-with-an-idle-lookup
 (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 270096 pins prior)
     (ts-resreg-state-p (ts-resrow-coordinate 57 0 ell pos limit) (nth 0 pins) prior)
     (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape)
     (ts-pv-output-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape))
   (ts-dual-lut-ready-p (ts-mp-state-at 270096 pins prior)))
 :hints (("Goal" :use (ts-tailgate-projection-domains
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 270096) (i 1024))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 1024) (n 269072))
      ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
      (:instance ts-lready-the-feedforward-normalization-through-activation-ends-with-an-idle-lookup
          (pins (nthcdr 1024 pins)) (prior (ts-mp-state-at 1024 pins prior))))
    :in-theory (union-theories '(ts-resrow-run-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-lready-the-312080-clocks-through-activation-establish-an-idle-lookup
 (let ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 312080 pins prior)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (ts-dual-lut-ready-p (ts-mp-state-at 312080 pins prior))))
 :hints (("Goal" :use (ts-tailgate-projection-domains
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 312080) (i 41984))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 41984) (n 270096))
      (:instance ts-outdat-the-trained-output-projections-reach-the-two-actual-residual-cuts (pc 55))
      (:instance ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span (pc 55) (ram (ts-fj-layer-state 24 ell pos ram tape)))
      (:instance ts-lready-the-attention-residual-through-activation-ends-with-an-idle-lookup
         (pins (nthcdr 41984 pins)) (prior (ts-mp-state-at 41984 pins prior))))
   :in-theory (union-theories '(ts-outdat-run-p ts-resrow-before ts-outdat-before ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     (:e ts-outwalk-end) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lready-the-410384-clock-layer-tail-restores-lookup-readiness
 (let* ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 410384 pins prior)
                (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
                (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (ts-dual-lut-ready-p (ts-mp-state-at 410384 pins prior))))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 410384) (i 312080))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 312080) (n 98304))
    (:instance ts-lready-the-312080-clocks-through-activation-establish-an-idle-lookup)
    (:instance ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates
       (q (nth 0 (nthcdr 312080 pins))))
    (:instance ts-lready-the-last-projection-and-residual-leave-the-lookup-ready-for-the-next-layer
      (pins (nthcdr 312080 pins)) (prior (ts-mp-state-at 312080 pins prior))))
   :in-theory (union-theories '(ts-tailgate-output-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lready-the-complete-trained-layer-restores-lookup-readiness
 (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
   (ts-dual-lut-ready-p (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior)))
 :hints (("Goal" :use (ts-lfront-clock-lengths
    ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary
    (:instance ts-lprob-suffix-first-pin (n (ts-lfront-output-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lfront-output-clock pos)) (n 410384))
    (:instance ts-lready-the-410384-clock-layer-tail-restores-lookup-readiness
       (pins (nthcdr (ts-lfront-output-clock pos) pins)) (prior (ts-mp-state-at (ts-lfront-output-clock pos) pins prior))))
   :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-lfront-layer-clock
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lready-a-completed-layer-delivers-the-next-normalizer-entry
 (let* ((clock (ts-lfront-layer-clock pos)) (out (ts-mp-state-at clock pins prior)))
  (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape) (< ell 4))
    (ts-midrms-aligned-p 2 0 (1+ ell) pos limit (nth clock pins) out)))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lfront-the-complete-fitted-layer-agrees-with-the-executable-layer
    ts-lready-the-complete-trained-layer-restores-lookup-readiness
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers
       (p (nth (ts-lfront-layer-clock pos) pins)) (prior (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))))
   :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p
      ts-tailroot-state-p ts-midrms-aligned-p ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
      (:e member-equal) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
