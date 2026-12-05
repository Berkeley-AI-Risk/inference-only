; Compute the trained feedforward gates on one history from the attention output at any layer.
(in-package "SV")
(include-book "fitted-trained-final-projection-to-normalizer-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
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

(defun ts-tailgate-output-p (ell pos limit q prior ram tape)
 (let ((before (ts-fj-layer-state 39 ell pos ram tape)))
   (and (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env q prior)) (ts-fp-safe-p prior)
        (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 86 prior before tape))))
(local (defthmd ts-tailgate-sites
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (natp ell) (ts-matrix-site-p 68 0 0 ell pos limit) (ts-fk-site-p 0 ell pos limit)))
 :hints (("Goal" :in-theory (enable ts-midrms-domain ts-matrix-site-p ts-matrix-columns ts-matrix-row-count ts-fk-site-p unsigned-byte-p integer-range-p)))))
(defthmd ts-tailgate-the-two-projections-and-all-172-activations-deliver-the-trained-output-projection-inputs
 (let ((input (ts-fj-layer-state 32 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 258688 pins prior)
       (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape))
    (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 258688 pins prior) ram tape)))
 :hints (("Goal" :use (ts-tailgate-sites
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 258688) (i 225664))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 225664) (n 33024))
     ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
     ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear
     (:instance ts-tailgate-activation-entry (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior)))
     (:instance ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual
       (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))))
     (:instance ts-fi-one-layer-of-33024-activation-clocks-reaches-the-output-projection
       (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior))))
   :in-theory (union-theories '(ts-tailgate-output-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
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

(defthmd ts-tailgate-the-feedforward-normalization-and-activation-supply-the-trained-gates-in-269072-clocks
 (implies (and (ts-midrms-domain 59 ell pos limit) (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 269072 pins prior) (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 28 ell pos ram tape) tape)
       (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 269072 pins prior) ram tape))
 :hints (("Goal" :use (ts-tailgate-layer-cuts
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 656))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 10384))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 258688))
      (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations
         (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear (pc 59))
      (:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual
          (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-tailgate-the-two-projections-and-all-172-activations-deliver-the-trained-output-projection-inputs
          (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior))))
   :in-theory (union-theories '(ts-sumlatch-run-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e <) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailgate-projection-domains
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (ts-ds-domain 55 0 ell pos limit) (ts-resrow-domain 57 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-ds-domain ts-resrow-domain ts-pc-site-p
       (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-tailgate-the-attention-residual-and-feedforward-block-deliver-the-trained-gates-in-270096-clocks
 (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 270096 pins prior)
     (ts-resreg-state-p (ts-resrow-coordinate 57 0 ell pos limit) (nth 0 pins) prior)
     (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape)
     (ts-pv-output-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape))
   (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 270096 pins prior) ram tape))
 :hints (("Goal" :use (ts-tailgate-projection-domains
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 270096) (i 1024))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 1024) (n 269072))
      ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
      (:instance ts-tailgate-the-feedforward-normalization-and-activation-supply-the-trained-gates-in-269072-clocks
          (pins (nthcdr 1024 pins)) (prior (ts-mp-state-at 1024 pins prior))))
    :in-theory (union-theories '(ts-resrow-run-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates
 (let ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 312080 pins prior)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (ts-tailgate-output-p ell pos limit q (ts-mp-state-at 312080 pins prior) ram tape)))
 :hints (("Goal" :use (ts-tailgate-projection-domains
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 312080) (i 41984))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 41984) (n 270096))
      (:instance ts-outdat-the-trained-output-projections-reach-the-two-actual-residual-cuts (pc 55))
      (:instance ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span (pc 55) (ram (ts-fj-layer-state 24 ell pos ram tape)))
      (:instance ts-tailgate-the-attention-residual-and-feedforward-block-deliver-the-trained-gates-in-270096-clocks
         (pins (nthcdr 41984 pins)) (prior (ts-mp-state-at 41984 pins prior))))
   :in-theory (union-theories '(ts-outdat-run-p ts-resrow-before ts-outdat-before ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     (:e ts-outwalk-end) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailgate-last-domain
 (implies (unsigned-byte-p 7 pos) (ts-midrms-domain 59 4 pos pos))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal))
    (theory 'minimal-theory))))))
(defthmd ts-tailgate-the-690146-clock-trained-token-follows-from-the-fifth-attention-output-with-no-later-datapath-assumptions
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-tailgate-last-domain
      ts-tailout-the-690146-clock-token-theorem-follows-from-the-post-activation-entry-and-its-trained-vectors
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 312080) (pins raw)
          (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates
         (ell 4) (limit pos) (q (nth 312080 raw)) (pins raw) (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx))))))
    :in-theory (union-theories '(ts-tailgate-output-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
