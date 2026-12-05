; Recover both SwiGLU arithmetic source operands from the original gate and up clocks.
(in-package "SV")
(include-book "fitted-trained-reached-final-normalizer-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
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

(local (defthmd ts-issue-the-attention-output-clock-is-natural
 (implies (unsigned-byte-p 7 pos) (natp (ts-lfront-output-clock pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lfront-output-clock ts-latt-clock-span
       ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
       natp unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))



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

(local (defthmd ts-issue-the-feedforward-domain-supplies-the-matrix-and-activation-layouts
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (natp ell) (ts-matrix-site-p 68 0 0 ell pos limit) (ts-fk-site-p 0 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-matrix-site-p ts-matrix-columns ts-matrix-row-count
      ts-fk-site-p natp unsigned-byte-p integer-range-p (:e equal) (:e <) (:e expt) (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-225664-gate-and-up-clocks-supply-the-original-swiglu-frame
 (let* ((logical (ts-fj-layer-state 32 ell pos ram tape))
        (out (ts-mp-state-at 225664 pins prior))
        (tail (nthcdr 225664 pins)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 225664 pins prior)
        (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
        (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior)
        (ts-head-logit-frame-realizes-reference-normalization-p prior logical tape)
        (ts-ref-x-ram-agrees-p prior logical tape))
   (and (ts-fi-entry-p 0 ell pos limit tail out)
        (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape out))))
 :hints (("Goal" :use (
      ts-issue-the-feedforward-domain-supplies-the-matrix-and-activation-layouts
      ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
      ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear
      (:instance ts-tailgate-activation-entry
         (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior)))
      (:instance ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual
         (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 225664) (j 0)))
   :in-theory (union-theories '(fix-of-number acl2::unicity-of-0 (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-236048-feedforward-clocks-supply-the-original-swiglu-frame
 (let* ((out (ts-mp-state-at 236048 pins prior)) (tail (nthcdr 236048 pins)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 236048 pins prior)
        (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
        (unsigned-byte-p 48 (ts-ff-frame-sum prior))
        (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 28 ell pos ram tape) tape))
   (and (ts-fi-entry-p 0 ell pos limit tail out)
        (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape out))))
 :hints (("Goal" :use (
      ts-tailgate-layer-cuts
      (:instance ts-issue-the-typed-feedforward-root-has-both-sum-words
         (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 236048) (i 656))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 236048) (i 10384))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 225664))
      (:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual
          (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-issue-the-225664-gate-and-up-clocks-supply-the-original-swiglu-frame
         (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 10384) (j 225664))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 10384) (j 0)))
   :in-theory (union-theories '(acl2::nthcdr-of-nthcdr fix-of-number acl2::unicity-of-0
       (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-issue-swiglu-prefix-induct (n m row)
 (if (zp n) (list m row) (ts-issue-swiglu-prefix-induct (1- n) (1- m) (1+ row)))))

(local (defthmd ts-issue-complete-swiglu-inputs-cover-the-reached-rows
 (implies (and (natp n) (natp m) (<= n m) (ts-fz-inputs-p m row ram tape prior))
   (ts-fz-inputs-p n row ram tape prior))
 :hints (("Goal" :induct (ts-issue-swiglu-prefix-induct n m row)
   :in-theory (union-theories '((:induction ts-issue-swiglu-prefix-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :expand ((ts-fz-inputs-p m row ram tape prior) (ts-fz-inputs-p n row ram tape prior))
    :in-theory (union-theories '(natp zp (:e natp) (:e zp) (:e binary-+) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-fz-inputs-p n row ram tape prior) (ts-fz-inputs-p 0 row ram tape prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-issue-the-completed-feedforward-inputs-supply-swiglu-at-its-reached-clock
 (let* ((norm (+ (ts-lfront-output-clock pos) 43008)) (cycle (+ norm 236048))
        (after (ts-mp-state-at cycle pins prior)) (tail (nthcdr cycle pins)))
   (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape) (ts-nc-live-window-p cycle pins prior))
     (and (ts-fi-entry-p 0 ell pos limit tail after)
          (ts-fz-inputs-p 172 0 (ts-fj-layer-state 38 ell pos ram tape) tape after))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains ts-issue-the-attention-output-clock-is-natural
      ts-issue-the-actual-attention-and-residual-clocks-supply-the-feedforward-normalizer
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lfront-output-clock pos) 43008 236048)) (i (+ (ts-lfront-output-clock pos) 43008)))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (+ (ts-lfront-output-clock pos) 43008)) (n 236048))
      (:instance ts-issue-the-236048-feedforward-clocks-supply-the-original-swiglu-frame
        (pins (nthcdr (+ (ts-lfront-output-clock pos) 43008) pins))
        (prior (ts-mp-state-at (+ (ts-lfront-output-clock pos) 43008) pins prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (k (+ (ts-lfront-output-clock pos) 43008)) (j 236048)))
   :in-theory (union-theories '(natp acl2::nthcdr-of-nthcdr acl2::nfix-when-natp
      acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      (:e natp) (:e nfix) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-swiglu-issue-operands-come-from-the-reached-layer
 (let* ((start (+ (ts-lfront-output-clock pos) 279056))
        (offset (+ (* 192 row) slot))
        (env (ts-mp-env-at (+ start offset) pins prior)))
  (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (natp row) (< row 172) (member-equal slot '(9 58))
                (ts-nc-live-window-p (+ start (1+ offset)) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-lpos-entry-domains ts-issue-the-attention-output-clock-is-natural
      ts-issue-the-completed-feedforward-inputs-supply-swiglu-at-its-reached-clock
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lfront-output-clock pos) 279056 (* 192 row) (1+ slot)))
        (i (+ (ts-lfront-output-clock pos) 279056)))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (+ (ts-lfront-output-clock pos) 279056)) (n (+ (* 192 row) (1+ slot))))
      (:instance ts-issue-complete-swiglu-inputs-cover-the-reached-rows
        (n (1+ row)) (m 172) (row 0) (ram (ts-fj-layer-state 38 ell pos ram tape))
        (prior (ts-mp-state-at (+ (ts-lfront-output-clock pos) 279056) pins prior)))
      (:instance ts-issue-the-swiglu-sweep-plumbs-the-operands-at-each-reached-row
        (n row) (row 0) (i slot) (ram (ts-fj-layer-state 38 ell pos ram tape))
        (pins (nthcdr (+ (ts-lfront-output-clock pos) 279056) pins))
        (prior (ts-mp-state-at (+ (ts-lfront-output-clock pos) 279056) pins prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (+ (ts-lfront-output-clock pos) 279056)) (j (+ (* 192 row) slot))))
   :in-theory (union-theories '(natp member-equal acl2::commutativity-of-+ acl2::commutativity-2-of-+
       acl2::associativity-of-+ acl2::fold-consts-in-+ (:e natp) (:e nfix) (:e equal) (:e binary-+) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
