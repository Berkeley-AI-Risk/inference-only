; Recover the attention value and feed-forward normalization divisors from reached states.
(in-package "SV")
(include-book "fitted-trained-accepted-layer-source-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))

(local (defthmd ts-lpos-entry-domains
 (implies (ts-lpos-entry-p ell pos limit pins prior ram tape)
    (and (unsigned-byte-p 3 ell) (< ell 5) (natp ell) (unsigned-byte-p 7 pos) (natp pos)
         (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-entry-p ts-midrms-domain acl2::unsigned-byte-p-forward natp
    (:e member-equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lscale-domain
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp (ts-awalk-span pos)) (natp (ts-scale-span pos))
       (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-lscale-origin-p ts-aslot-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span
        natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-resreg-state-p))))))

(local (defthmd ts-lscale-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lprob-original-time
 (implies (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
    (and (ts-rwalk-domain ell pos limit) (natp (ts-lprob-scale-span pos)) (natp (ts-probs-span pos))
         (natp (ts-lprob-layer-span pos))))
 :hints (("Goal" :use (ts-lscale-domain)
    :in-theory (e/d (ts-lprob-layer-origin-p ts-rwalk-domain ts-lprob-scale-span ts-lprob-layer-span ts-probs-span natp unsigned-byte-p integer-range-p)
      (ts-lscale-origin-p ts-nc-live-window-p))))))

(defthmd ts-issue-the-reached-probability-sweep-supplies-the-fitted-value-frame
 (let* ((end (ts-lprob-layer-span pos))
        (out (ts-mp-state-at end pins prior))
        (tail (nthcdr end pins)))
  (implies (and (ts-lprob-layer-origin-p ell pos limit pins prior ram tape)
                (ts-lprob-initial-reference-heads-p ram tape)
                (ts-nc-live-window-p (+ end (ts-vwalk-span pos)) pins prior)
                (ts-lprob-values-agree-p ell pos prior ram tape))
    (and (ts-vframe-entry-p ell pos limit tail out)
         (ts-vdot-inputs-through 7 pos 7 ell pos out)
         (ts-vns-heads-ready-p 8 out))))
 :hints (("Goal" :use (
     ts-lprob-original-time
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-lprob-layer-span pos)) (n (ts-vwalk-span pos)))
     (:instance ts-lprob-the-complete-score-and-probability-prefix-delivers-the-controller-and-preserves-the-residual (probe 0))
     ts-lprob-the-complete-score-and-probability-prefix-supplies-the-executable-value-inputs
     (:instance ts-lvalue-matching-probabilities-and-cached-values-establish-all-physical-normalizer-inputs
        (prior (ts-mp-state-at (ts-lprob-layer-span pos) pins prior))
        (ram (ts-lscale-reference-after ell pos ram tape))))
   :in-theory (union-theories '(ts-vframe-entry-p ts-lprob-layer-origin-p ts-rwalk-domain ts-vwalk-point
       ts-eprob-point ts-awalk-point ts-vwalk-span natp unsigned-byte-p integer-range-p (:e expt) ts-lscale-first-pin (:e natp) (:e nfix) (:e binary-+)
       (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-issue-attention-value-clock-bounds
 (implies (unsigned-byte-p 7 pos)
   (let ((probability (ts-lprob-layer-span pos)) (scale (ts-lprob-scale-span pos)) (value (ts-vwalk-span pos)))
     (and (natp probability) (natp scale) (natp value)
          (<= 109456 (+ 109456 probability value))
          (<= (+ 109456 scale) (+ 109456 probability value))
          (<= (+ 109456 probability) (+ 109456 probability value)))))
 :hints (("Goal" :in-theory (union-theories '(ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span
      ts-probs-span ts-vwalk-span natp unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-value-entry-from-reached-layer-prefix
 (let* ((clock (+ 109456 (ts-lprob-layer-span pos)))
        (start (ts-mp-state-at clock pins prior)))
   (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                 (ts-nc-live-window-p (+ clock (ts-vwalk-span pos)) pins prior))
     (and (ts-vframe-entry-p ell pos limit (nthcdr clock pins) start)
          (ts-vdot-inputs-through 7 pos 7 ell pos start)
          (ts-vns-heads-ready-p 8 start))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains ts-issue-attention-value-clock-bounds
      ts-issue-the-first-109456-layer-clocks-establish-the-score-entry
      ts-lcache-the-fitted-score-entry-has-the-executable-causal-value-words
      ts-issue-the-attention-score-and-scale-prefix-has-its-executable-entry
      (:instance ts-issue-the-reached-probability-sweep-supplies-the-fitted-value-frame
        (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (ram (ts-lcache-reference-score-entry ell pos ram tape)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ 109456 (ts-lprob-layer-span pos) (ts-vwalk-span pos))) (i 109456))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ 109456 (ts-lprob-layer-span pos) (ts-vwalk-span pos))) (i (+ 109456 (ts-lprob-scale-span pos))))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k 109456) (n (+ (ts-lprob-layer-span pos) (ts-vwalk-span pos))))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (+ (ts-lprob-layer-span pos) (ts-vwalk-span pos))) (i (ts-lprob-layer-span pos)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (k 109456) (j (ts-lprob-layer-span pos))))
   :in-theory (union-theories '(ts-lprob-layer-origin-p acl2::nthcdr-of-nthcdr acl2::nfix-when-natp
      acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
      natp (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-attention-division-uses-the-completed-probability-and-value-clocks
 (let* ((entry (+ 109456 (ts-lprob-layer-span pos)))
        (offset (+ (ts-vwalk-span pos) (* 128 row) 2))
        (clock (+ entry offset)))
   (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                 (natp row) (< row 64) (ts-nc-live-window-p (1+ clock) pins prior))
     (and (ts-exp-source-ready-p (ts-mp-env-at clock pins prior))
          (ts-div-source-ready-p (ts-mp-env-at clock pins prior)))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains ts-issue-attention-value-clock-bounds
      ts-issue-value-entry-from-reached-layer-prefix
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ 109456 (ts-lprob-layer-span pos) (ts-vwalk-span pos) (* 128 row) 3))
        (i (+ 109456 (ts-lprob-layer-span pos) (ts-vwalk-span pos))))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (+ 109456 (ts-lprob-layer-span pos))) (n (+ (ts-vwalk-span pos) (* 128 row) 3)))
      (:instance ts-issue-the-reached-weighted-value-sweep-prepares-each-attention-divider
        (n row) (pins (nthcdr (+ 109456 (ts-lprob-layer-span pos)) pins))
        (prior (ts-mp-state-at (+ 109456 (ts-lprob-layer-span pos)) pins prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (+ 109456 (ts-lprob-layer-span pos))) (j (+ (ts-vwalk-span pos) (* 128 row) 2))))
   :in-theory (union-theories '(natp (:type-prescription ts-vwalk-span) (:type-prescription ts-lprob-layer-span)
      acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
      (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-issue-attention-output-prefix-p (ell pos limit pins prior ram tape)
 (and (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
      (ts-nc-live-window-p (ts-lfront-output-clock pos) pins prior)))

(local (defthmd ts-lcache-geometry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp ell) (natp pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rwalk-domain
     acl2::unsigned-byte-p-forward natp (:e member-equal) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lfront-attention-plan-has-these-three-consecutive-parts
 (let ((plan (acl2::tp-attend ell pos)))
  (equal (append (take 2 plan) (take 3 (nthcdr 2 plan)) (nthcdr 5 plan)) plan))
 :hints (("Goal" :in-theory (enable acl2::tp-attend acl2::tp-block)))))

(local (defthmd ts-lfront-layer-ends-attention-at-block-24
 (equal (take 24 (acl2::tp-layer ell pos))
        (append (take 15 (acl2::tp-layer ell pos)) (acl2::tp-attend ell pos)))
 :hints (("Goal" :in-theory (enable acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-block)))))

(local (defthmd ts-lfront-executable-attention-finishes-at-the-layer-projection-boundary
 (equal (ts-latt-reference-attention-output ell pos (ts-lcache-reference-score-entry ell pos ram tape) tape)
        (ts-fj-layer-state 24 ell pos ram tape))
 :hints (("Goal" :use (ts-lfront-attention-plan-has-these-three-consecutive-parts ts-lfront-layer-ends-attention-at-block-24
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 15 (acl2::tp-layer ell pos))) (acl2::q (acl2::tp-attend ell pos))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 2 (acl2::tp-attend ell pos)))
          (acl2::q (append (take 3 (nthcdr 2 (acl2::tp-attend ell pos))) (nthcdr 5 (acl2::tp-attend ell pos))))
          (acl2::ram (ts-fj-layer-state 15 ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 3 (nthcdr 2 (acl2::tp-attend ell pos)))) (acl2::q (nthcdr 5 (acl2::tp-attend ell pos)))
          (acl2::ram (ts-lcache-reference-score-entry ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-latt-reference-attention-output ts-lcache-reference-score-entry ts-lscale-reference-after
         ts-fj-layer-state acl2::s14-m1-layer-state) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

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
  :in-theory (union-theories '(ts-lfront-output-clock ts-lfront-layer-clock ts-latt-clock-span ts-lprob-layer-span
       ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span ts-rwalk-domain ts-midrms-domain
       natp unsigned-byte-p integer-range-p (:e member-equal) (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
  :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lfront-reaching-score-entry-supplies-all-attention-conditions
 (let* ((k 109456) (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-issue-attention-output-prefix-p ell pos limit pins prior ram tape)
   (and (ts-latt-from-score-p ell pos limit tail st entry tape) (ts-latt-reference-sums-zero-p entry tape)
        (ts-ref-x-ram-agrees-p st entry tape))))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
    ts-lcache-the-executable-score-entry-has-initialized-maxima-and-sums
    ts-lcache-the-fitted-score-entry-has-the-executable-query-and-causal-key-words
    ts-lcache-the-fitted-score-entry-has-the-executable-causal-value-words ts-lcache-the-fitted-score-entry-retains-the-executable-residual
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-output-clock pos)) (i (ts-lfront-output-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109456) (n (ts-latt-clock-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (ts-awalk-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (+ (ts-awalk-span pos) (ts-scale-span pos))))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (ts-lprob-layer-span pos)))
    (:instance ts-lprob-suffix-first-pin (n 109456)))
  :in-theory (union-theories '(ts-issue-attention-output-prefix-p ts-lcache-initial-pages-p ts-lfront-output-clock
       ts-latt-from-score-p ts-lprob-layer-origin-p ts-lscale-origin-p ts-aslot-entry-p ts-awalk-point
       (:e natp) (:e nfix) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-reached-attention-output-supplies-the-original-projection-frame
 (let* ((end (ts-lfront-output-clock pos)) (out (ts-mp-state-at end pins prior))
        (model (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (ts-issue-attention-output-prefix-p ell pos limit pins prior ram tape)
    (and (ts-ref-x-ram-agrees-p out model tape) (ts-src-input-vector-agrees-p 55 out model tape)
         (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth end pins) out))))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lfront-reaching-score-entry-supplies-all-attention-conditions
       ts-lfront-executable-attention-finishes-at-the-layer-projection-boundary
       (:instance ts-latt-the-complete-fitted-attention-span-delivers-the-reference-residual-and-the-whole-projection-vector
        (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior)) (ram (ts-lcache-reference-score-entry ell pos ram tape))))
   :in-theory (union-theories '(ts-issue-attention-output-prefix-p ts-lcache-initial-pages-p ts-lfront-output-clock
       acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-+
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e nfix) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-issue-the-reached-layer-supplies-the-attention-output-prefix
 (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
               (ts-nc-live-window-p (ts-lfront-output-clock pos) pins prior))
    (ts-issue-attention-output-prefix-p ell pos limit pins prior ram tape))
 :hints (("Goal" :use (ts-lpos-entry-domains
       ts-issue-the-first-109456-layer-clocks-establish-the-score-entry
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-output-clock pos)) (i 109456)))
   :in-theory (union-theories '(ts-issue-attention-output-prefix-p ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span
     ts-vwalk-span unsigned-byte-p integer-range-p natp (:e expt) (:e binary-+) (:e equal) (:e <))
         (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-feedforward-coordinates-determine-the-projection-and-residual-sites
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (ts-ds-domain 55 0 ell pos limit) (ts-resrow-domain 57 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-ds-domain ts-resrow-domain ts-pc-site-p
       (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-issue-the-43008-attention-projection-and-residual-clocks-reach-feedforward-normalization
 (let* ((before (ts-fj-layer-state 24 ell pos ram tape))
        (out (ts-mp-state-at 43008 pins prior))
        (tail (nthcdr 43008 pins)))
  (implies (and (ts-midrms-domain 59 ell pos limit)
       (ts-nc-live-window-p 43008 pins prior)
       (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
       (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (and (ts-ref-x-ram-agrees-p out (ts-fj-layer-state 28 ell pos ram tape) tape)
         (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 tail) out)
         (unsigned-byte-p 48 (ts-ff-frame-sum out)))))
 :hints (("Goal" :use (
      ts-issue-the-feedforward-coordinates-determine-the-projection-and-residual-sites
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 43008) (i 41984))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 41984) (n 1024))
      (:instance ts-outdat-the-trained-output-projections-reach-the-two-actual-residual-cuts (pc 55))
      (:instance ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span
        (pc 55) (ram (ts-fj-layer-state 24 ell pos ram tape)))
      (:instance ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
        (pins (nthcdr 41984 pins)) (prior (ts-mp-state-at 41984 pins prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 41984) (j 1024)))
   :in-theory (union-theories '(ts-outdat-run-p ts-resrow-run-p ts-resrow-before ts-outdat-before
       acl2::nthcdr-of-nthcdr acl2::nth-of-nthcdr
       (:e ts-outwalk-end) (:e nfix) (:e natp) (:e <) (:e binary-+) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-typed-feedforward-root-has-both-sum-words
 (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 656 pins prior)
       (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
       (ts-ref-x-ram-agrees-p prior ram tape) (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (and (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 656 pins prior)))
         (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
 :hints (("Goal" :use (
       (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pc 59))
       (:instance ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear (pc 59)))
   :in-theory (union-theories '(ts-sumlatch-run-p (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-a-reached-feedforward-normalization-row-has-its-original-divisor
 (let* ((i (+ 674 (* 152 row))) (env (ts-mp-env-at i pins prior)))
   (implies (and (ts-midrms-domain 59 ell pos limit)
         (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
         (ts-ref-x-ram-agrees-p prior ram tape)
         (unsigned-byte-p 48 (ts-ff-frame-sum prior))
         (natp row) (< row 64) (ts-nc-live-window-p (1+ i) pins prior))
     (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-issue-the-typed-feedforward-root-has-both-sum-words
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 675 (* 152 row))) (i 656))
      (:instance ts-issue-the-fitted-rms-gain-reads-its-source-operands-from-a-reached-root
        (pc 59) (i 18) (n row)))
    :in-theory (union-theories '(natp acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::associativity-of-+
               (:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-attention-output-clock-is-natural
 (implies (unsigned-byte-p 7 pos) (natp (ts-lfront-output-clock pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lfront-output-clock ts-latt-clock-span
       ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
       natp unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-actual-attention-and-residual-clocks-supply-the-feedforward-normalizer
 (let* ((cut (ts-lfront-output-clock pos))
        (clock (+ cut 43008))
        (out (ts-mp-state-at clock pins prior))
        (tail (nthcdr clock pins)))
  (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (ts-nc-live-window-p clock pins prior))
    (and (ts-midrms-domain 59 ell pos limit)
         (ts-ref-x-ram-agrees-p out (ts-fj-layer-state 28 ell pos ram tape) tape)
         (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 tail) out)
         (unsigned-byte-p 48 (ts-ff-frame-sum out)))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains ts-issue-the-attention-output-clock-is-natural
      ts-issue-the-reached-layer-supplies-the-attention-output-prefix
      ts-issue-the-reached-attention-output-supplies-the-original-projection-frame
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (+ (ts-lfront-output-clock pos) 43008)) (i (ts-lfront-output-clock pos)))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
         (k (ts-lfront-output-clock pos)) (n 43008))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
         (k (ts-lfront-output-clock pos)) (j 43008))
      (:instance ts-issue-the-43008-attention-projection-and-residual-clocks-reach-feedforward-normalization
         (pins (nthcdr (ts-lfront-output-clock pos) pins))
         (prior (ts-mp-state-at (ts-lfront-output-clock pos) pins prior))))
   :in-theory (union-theories '(ts-midrms-domain acl2::nthcdr-of-nthcdr acl2::nfix-when-natp ts-lprob-suffix-first-pin
      acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      natp (:e natp) (:e nfix) (:e member-equal) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-feedforward-normalization-divisor-uses-the-reached-layer
 (let* ((start (+ (ts-lfront-output-clock pos) 43008))
        (offset (+ 674 (* 152 row)))
        (env (ts-mp-env-at (+ start offset) pins prior)))
  (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape) (natp row) (< row 64)
                (ts-nc-live-window-p (+ start (1+ offset)) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains ts-issue-the-attention-output-clock-is-natural
      ts-issue-the-actual-attention-and-residual-clocks-supply-the-feedforward-normalizer
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lfront-output-clock pos) 43008 675 (* 152 row)))
        (i (+ (ts-lfront-output-clock pos) 43008)))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (+ (ts-lfront-output-clock pos) 43008)) (n (+ 675 (* 152 row))))
      (:instance ts-issue-a-reached-feedforward-normalization-row-has-its-original-divisor
        (pins (nthcdr (+ (ts-lfront-output-clock pos) 43008) pins))
        (prior (ts-mp-state-at (+ (ts-lfront-output-clock pos) 43008) pins prior))
        (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (+ (ts-lfront-output-clock pos) 43008)) (j (+ 674 (* 152 row)))))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
       acl2::fold-consts-in-+ (:e natp) (:e nfix) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
