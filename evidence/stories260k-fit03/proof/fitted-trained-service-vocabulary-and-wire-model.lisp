; Bind the reached vocabulary and mass clocks to the independent UART model.
(in-package "SV")
(include-book "fitted-trained-service-passive-and-sampler-frontiers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-indexed-schedule-prefixes-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins))
          (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins)
           :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
 (implies (natp n)
   (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior)
          (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::fix fix-of-number acl2::unicity-of-0 (:e zp) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailbus-slot-env
 (equal (ts-head-arithmetic-slot-env n pins prior) (ts-mp-env-at n pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-mp-env-at ts-qn-env ts-last-indexed-slot-state-is-the-original-clock-state)
  (theory 'minimal-theory))))))
(local (defthmd ts-tailbus-one-pin
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior)) :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))
(local (defthmd ts-tailbus-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailbus-first-pin
 (equal (ts-row-edge-env (caar (ts-fb-ticks 4096 0 pins)) (cadar (ts-fb-ticks 4096 0 pins)) prior) (ts-mp-env-at 0 pins prior))
 :hints (("Goal" :expand ((ts-fb-ticks 4096 0 pins)) :in-theory (union-theories '(ts-tailbus-zero ts-mp-env-at ts-qn-env car-cons (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))

(local (defthmd ts-lpos-prefix-clock-natural
 (implies (and (natp pos) (natp n))
   (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (e/d (ts-lpos-prefix-clock ts-lpos-one-position-clock-is-linear-in-causal-length natp zp)
       (ts-lpos-end-clock))))))

(local (defthmd ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
 (equal (ts-lpos-request-before-scoring-clock cached limit)
        (+ (ts-kfinal-request-last-layer-clock cached limit) 14480))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-last-layer-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock
       ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-a-position-clock-is-natural-for-every-causal-position
 (implies (unsigned-byte-p 7 limit)
   (natp (ts-lpos-end-clock limit)))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
 (let ((k (ts-lpos-prefix-clock cached (- limit cached))))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
     (and (natp k) (natp (+ k 520)) (<= 520 (ts-lpos-end-clock limit)))))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-natural (pos cached) (n (- limit cached))))
   :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-scoring-cut-follows-the-full-last-tape-position
 (let* ((k (ts-lpos-request-terminal-clock cached limit))
        (end (ts-kfinal-request-last-layer-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp k) (natp end) (natp (+ k 520)) (<= (+ k 520) score) (<= end score)
        (equal score (+ k (ts-lpos-end-clock limit) 14480)))))
 :hints (("Goal" :use (ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
                       ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
                       ts-kfinal-a-position-clock-is-natural-for-every-causal-position)
   :in-theory (union-theories '(ts-lpos-request-terminal-clock ts-kfinal-request-last-layer-clock
       natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::associativity-of-+ acl2::fold-consts-in-+ (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-accepted-clock-cuts-for-scoring-and-draw
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (and (equal score (+ 4096 clear)) (equal draw (+ 268288 clear))
       (equal draw (+ 264192 score)) (equal commit (+ 1090 draw))))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
      ts-lpos-request-before-scoring-clock ts-lpos-request-draw-clock ts-lpos-request-commit-clock
      ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-service-the-accepted-clock-cuts-are-natural
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp clear) (natp score) (natp draw))))
 :hints (("Goal" :use (ts-service-the-accepted-clock-cuts-for-scoring-and-draw
                         ts-service-the-scoring-cut-follows-the-full-last-tape-position)
   :in-theory (union-theories '(ts-kfinal-request-clearing-clock natp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailbus-clock-span
 (implies (and (natp k) (natp n) (<= (+ k n) 268288) (<= n 262144) (ts-nc-live-window-p 268288 pins prior))
   (and (equal (len (ts-fb-ticks n k pins)) n)
      (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))
      (ts-head-clock-uncanceled-window-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior) 0)
      (equal (ts-row-replay (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))
      (equal (ts-head-arithmetic-slot-state n (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))))
 :hints (("Goal" :use (ts-last-live-interval (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 268288) (i (+ k n)))
     (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks n k pins)) (pos 0) (prior (ts-mp-state-at k pins prior)))
     (:instance ts-range-tick-state (i n)) ts-fb-replaying-any-interval-reaches-the-same-physical-state)
   :in-theory (union-theories '(ts-last-indexed-slot-state-is-the-original-clock-state ts-range-length natp acl2::unicity-of-0 fix (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailbus-qualified-scan
 (let ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)))
  (implies (and (ts-nc-live-window-p 268288 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
     (ts-head-logit-frame-realizes-reference-normalization-p prior normalized tape))
   (ts-head-maximum-qualified-scan-p clears head prior)))
 :hints (("Goal" :use ((:instance ts-tailbus-clock-span (k 0) (n 4096)) (:instance ts-tailbus-clock-span (k 4096) (n 262144))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 4096 0 pins)) (pos 0))
   (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined (frame prior))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 268288) (i 4097)) (:instance ts-tailbus-one-pin (i 4096))
   (:instance ts-range-tick-env (k 4096) (n 262144) (i 0)))
 :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-tailbus-first-pin ts-tailbus-slot-env ts-tailbus-zero
    (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-reached-trained-draw-entry-has-typed-sampler-controls
 (let* ((draw (ts-mp-env-at 268288 pins prior))
        (norm (ts-head-logit-reference-normalization pos ram tape)))
  (implies (and (ts-nc-live-window-p 268288 pins prior)
                (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
                (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 4096 pins prior)) 0)
                (ts-head-logit-frame-realizes-reference-normalization-p prior norm tape))
   (and (equal (svex-eval (ts-control-core-busy-form) draw) 0)
        (equal (svex-eval (ts-control-phase-form) draw) 5)
        (ts-link-core-inputs-p draw)
        (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) draw)))))
 :hints (("Goal" :use (
      (:instance ts-tailbus-qualified-scan (normalized (ts-head-logit-reference-normalization pos ram tape)))
      (:instance ts-tailbus-clock-span (k 0) (n 4096))
      (:instance ts-tailbus-clock-span (k 4096) (n 262144))
      (:instance ts-tailbus-clock-span (k 266240) (n 2048))
      (:instance ts-range-tick-env (k 4096) (n 262144) (i 0))
      (:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
         (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins))
         (mass-pins (ts-fb-ticks 2048 266240 pins)) (frame prior)
         (next-rst (car (nth 268288 pins))) (next-rx (cadr (nth 268288 pins))))
      (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample
         (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins))
         (mass-pins (ts-fb-ticks 2048 266240 pins)) (frame prior)
         (next-rst (car (nth 268288 pins))) (next-rx (cadr (nth 268288 pins))))
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         (env (ts-mp-env-at 268288 pins prior))))
   :in-theory (union-theories '(ts-tailbus-zero ts-tailbus-slot-env ts-mp-env-at ts-qn-env
      unsigned-byte-p integer-range-p (:e expt) (:e integerp) (:e <) (:e equal) (:e natp) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-service-the-indexed-score-prefix-has-the-exact-length
 (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defthmd ts-service-deadline-replay-is-clock-replay
 (equal (ts-deadline-state-after history prior) (ts-row-replay history prior))
 :hints (("Goal" :induct (ts-row-replay history prior)
  :in-theory (union-theories '(ts-row-replay ts-deadline-state-after) (theory 'minimal-theory))))))

(local (defthmd ts-service-mp-state-is-its-vocabulary-entry-observation
 (implies (equal (ts-body-state env) (ts-deadline-head-state limit))
   (equal (svex-eval (ts-control-core-busy-form) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-deadline-head-state ts-body-state ts-launch-observe
       ts-head-clock-field ts-control-core-busy-form cons-equal car-cons cdr-cons)
      (theory 'minimal-theory))))))

(local (defthmd ts-service-the-entry-supplies-the-accepted-launch-and-clock-bounds
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
   (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
        (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use (ts-issue-the-request-entry-has-legal-start-and-limit)
   :in-theory (union-theories '(ts-lpos-request-entry-p) (theory 'minimal-theory))))))

(local (defthmd ts-service-the-precursor-supplies-the-qualified-deadline-replay
 (let* ((limit (ts-lpos-request-limit regs))
        (history (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)))
  (implies (ts-lpos-request-precursor-p rst rx prior regs cached pins)
   (ts-run-contacts-p history (ts-lpos-launched-state rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-request-precursor-p) (theory 'minimal-theory))))))
(local (defthmd ts-service-a-positive-indexed-work-prefix-has-a-first-clock
 (implies (posp n) (consp (ts-fb-ticks n 0 pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 pins))
   :in-theory (union-theories '(posp zp (:e consp) (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-service-the-precursor-has-the-model-activity-guard
 (let* ((limit (ts-lpos-request-limit regs))
        (history (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached limit) 0 pins)))
  (implies (ts-lpos-request-precursor-p rst rx prior regs cached pins)
     (ts-run-before-head-p (ts-run-initial cached limit) history)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-request-precursor-p) (theory 'minimal-theory))))))

(defthmd ts-service-the-reached-vocabulary-entry-has-typed-active-controls
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (env (ts-mp-env-at score pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p score pins start))
   (and (equal (svex-eval (ts-control-core-busy-form) env) 1)
        (equal (svex-eval (ts-control-phase-form) env) 0)
        (ts-link-core-inputs-p env)
        (implies (equal (svex-eval (ts-control-cancel-form) env) 0)
          (and (ts-head-clock-live-mac-p env) (equal (ts-head-clock-position env) 0))))))
 :hints (("Goal" :use (
     ts-service-the-entry-supplies-the-accepted-launch-and-clock-bounds
     ts-service-the-precursor-supplies-the-qualified-deadline-replay
     ts-service-the-precursor-has-the-model-activity-guard
     (:instance ts-service-a-positive-indexed-work-prefix-has-a-first-clock
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
     ts-service-the-reached-scoring-boundary-has-the-pre-scoring-control-history
     (:instance ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline (limit (ts-lpos-request-limit regs)))
     (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
     (:instance ts-service-the-indexed-score-prefix-has-the-exact-length
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (k 0))
     (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock
        (first cached) (limit (ts-lpos-request-limit regs)))
     (:instance ts-deadline-scoring-starts-at-the-closed-form-model-clock
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
     (:instance ts-deadline-terminal-pins-leave-the-observed-cursor-unchanged
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
        (prior (ts-lpos-launched-state rst rx prior))
        (next-rst (car (nth (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins)))
        (next-rx (cadr (nth (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))))
     (:instance ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
        (q (nth (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins)))
     (:instance ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-service-mp-state-is-its-vocabulary-entry-observation
        (limit (ts-lpos-request-limit regs))
        (env (ts-mp-env-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                            pins (ts-lpos-launched-state rst rx prior))))
     (:instance ts-deadline-the-first-row-is-a-live-vocabulary-mac
        (limit (ts-lpos-request-limit regs))
        (env (ts-mp-env-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                            pins (ts-lpos-launched-state rst rx prior))))
     (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
        (env (ts-mp-env-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                            pins (ts-lpos-launched-state rst rx prior)))))
   :in-theory (union-theories '(ts-lpos-request-limit ts-lpos-launched-state ts-deadline-from-range ts-service-deadline-replay-is-clock-replay
       ts-mp-env-at ts-qn-env ts-body-current ts-head-clock-position ts-head-clock-pack-position
       posp natp unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e binary-*) (:e unsigned-byte-p))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-the-qualifying-live-interval-is-a-head-prefix
 (implies (and (natp k) (natp count) (<= count 262144)
               (ts-nc-live-window-p (+ k count) pins prior))
   (and (equal (len (ts-fb-ticks count k pins)) count)
        (ts-head-clock-uncanceled-window-p (ts-fb-ticks count k pins) (ts-mp-state-at k pins prior) 0)))
 :hints (("Goal" :use (
     (:instance ts-last-live-interval (n count))
     (:instance ts-range-length (n count))
     (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows
       (history (ts-fb-ticks count k pins)) (pos 0) (prior (ts-mp-state-at k pins prior))))
   :in-theory (union-theories '(natp fix-of-number acl2::unicity-of-0 (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-reached-vocabulary-prefix-has-typed-active-and-noncommitting-controls
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (i (+ score n)) (env (ts-mp-env-at i pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (<= n 262144) (ts-nc-live-window-p i pins start))
   (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
        (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
        (ts-link-core-inputs-p env))))
 :hints (("Goal" :cases ((equal n 0)) :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
          (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) n))
          (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
          (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
          (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) n))
          (i (+ 1 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
          (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-tailbus-one-pin
          (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
          (prior (ts-lpos-launched-state rst rx prior)))
      ts-service-the-reached-vocabulary-entry-has-typed-active-controls
      (:instance ts-service-the-qualifying-live-interval-is-a-head-prefix
          (count n) (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
          (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-range-tick-env (n n) (i 0)
          (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
          (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-range-tick-state (n n) (i n)
          (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
          (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-service-a-live-vocabulary-prefix-types-the-next-arbitrary-pin-edge
          (k (1- n))
          (pins (ts-fb-ticks n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
          (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                    pins (ts-lpos-launched-state rst rx prior)))
          (next-rst (car (nth (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) n) pins)))
          (next-rx (cadr (nth (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) n) pins)))))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-env ts-head-arithmetic-slot-env
       ts-last-indexed-slot-state-is-the-original-clock-state
       ts-service-core-idle-p ts-service-core-completion-p
       natp posp acl2::commutativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0
       (:e natp) (:e equal) (:e <) (:e integerp) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-service-any-reached-clock-span-preserves-its-states
 (implies (and (natp k) (natp n) (<= n 262144) (ts-nc-live-window-p (+ k n) pins prior))
   (and (equal (len (ts-fb-ticks n k pins)) n)
      (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))
      (ts-head-clock-uncanceled-window-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior) 0)
      (equal (ts-row-replay (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))
      (equal (ts-head-arithmetic-slot-state n (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))))
 :hints (("Goal" :use (ts-last-live-interval
     (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks n k pins)) (pos 0) (prior (ts-mp-state-at k pins prior)))
     (:instance ts-range-tick-state (i n)) ts-fb-replaying-any-interval-reaches-the-same-physical-state)
   :in-theory (union-theories '(ts-last-indexed-slot-state-is-the-original-clock-state ts-range-length natp acl2::unicity-of-0 fix (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-service-only-the-reached-score-clocks-are-needed-to-qualify-the-head
 (let ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)))
  (implies (and (ts-nc-live-window-p 266240 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
     (ts-head-logit-frame-realizes-reference-normalization-p prior normalized tape))
   (ts-head-maximum-qualified-scan-p clears head prior)))
 :hints (("Goal" :use ((:instance ts-service-any-reached-clock-span-preserves-its-states (k 0) (n 4096))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 266240) (i 4096)) (:instance ts-service-any-reached-clock-span-preserves-its-states (k 4096) (n 262144))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 4096 0 pins)) (pos 0))
   (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined (frame prior))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 266240) (i 4097)) (:instance ts-tailbus-one-pin (i 4096))
   (:instance ts-range-tick-env (k 4096) (n 262144) (i 0)))
 :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-tailbus-first-pin ts-tailbus-slot-env ts-tailbus-zero
    (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-service-the-interruptible-mass-prefix-has-active-controls-on-its-next-edge
 (let* ((score (ts-head-logit-reference-normalization pos ram tape))
        (env (ts-mp-env-at (+ 266240 n) pins prior)))
  (implies (and (natp n) (<= n 2048) (ts-nc-live-window-p (+ 266240 n) pins prior)
                (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
                (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 4096 pins prior)) 0)
                (ts-head-logit-frame-realizes-reference-normalization-p prior score tape))
   (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
        (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
        (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 266240 n)) (i 266240))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 266240 n)) (i 4096))
      (:instance ts-service-only-the-reached-score-clocks-are-needed-to-qualify-the-head
         (normalized (ts-head-logit-reference-normalization pos ram tape)))
      (:instance ts-service-any-reached-clock-span-preserves-its-states (k 0) (n 4096))
      (:instance ts-service-any-reached-clock-span-preserves-its-states (k 4096) (n 262144))
      (:instance ts-range-tick-env (k 4096) (n 262144) (i 0))
      (:instance ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum
         (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
         (next-rst (car (nth 0 (nthcdr 266240 pins)))) (next-rx (cadr (nth 0 (nthcdr 266240 pins)))))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 266240))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 266240) (j n))
      (:instance ts-service-an-elapsed-mass-prefix-types-the-next-edge-even-if-it-cancels
         (best (ts-head-maximum-model-rows 512 prior 0))
         (pins (nthcdr 266240 pins)) (prior (ts-mp-state-at 266240 pins prior))))
    :in-theory (union-theories '(ts-tailbus-zero ts-tailbus-slot-env ts-mp-env-at ts-qn-env
       natp fix-of-number acl2::commutativity-of-+ acl2::unicity-of-0 (:e natp) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-reached-accepted-mass-prefix-supplies-the-next-active-controls
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (i (+ score 262144 n)) (env (ts-mp-env-at i pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (<= n 2048) (ts-nc-live-window-p i pins start))
   (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
        (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
        (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
      (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 262144 n))
         (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
      ts-service-the-scoring-prefix-attaches-the-trained-normalizer-frame
      ts-service-the-sampler-is-idle-on-the-reached-vocabulary-entry
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
         (n (+ 266240 n)) (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
         (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)))
         (j (+ 266240 n)) (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
         (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)))
         (j 4096) (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
         (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)))
         (j 0) (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-service-the-interruptible-mass-prefix-has-active-controls-on-its-next-edge
         (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
         (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
         (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))
                             pins (ts-lpos-launched-state rst rx prior)))))
   :in-theory (union-theories '(natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
       (:e natp) (:e equal) (:e <) (:e integerp) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; The observer keeps UART state, token tape, cached length, request countdown,
; and the packet history in reverse order. Its inputs are the sampled pins.
(defun ts-sampled-clock-start ()
 (list (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0))
       nil 0 0 nil))

(defun ts-sampled-clock-interface (pin s)
 (let* ((rst (car pin)) (rx (cadr pin))
        (receiver (nth 0 s)) (regs (nth 1 s)) (transmitter (nth 2 s))
        (remaining (nfix (nth 5 s))) (complete (equal remaining 1)) (active (posp remaining))
        (row (ts-service-model-core-row rst rx active complete 0))
        (packet (ts-link-packet-row row transmitter))
        (action (car (ts-packet-command-step packet (nth 6 receiver) regs)))
        (token (if (and complete (not (member-eq action '(:reset :clear))))
                   (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) (nth 3 s)
                         (ts-packet-generator-words (reverse (nth 6 s)))))
                 0)))
  (ts-service-model-core-row rst rx active complete token)))

(defun ts-sampled-clock-step (pin s)
 (let* ((receiver (nth 0 s)) (regs (nth 1 s)) (transmitter (nth 2 s))
        (tape (nth 3 s)) (cached (nth 4 s)) (remaining (nfix (nth 5 s)))
        (active (posp remaining))
        (row (ts-sampled-clock-interface pin s))
        (packet (ts-link-packet-row row transmitter))
        (byte (nth 6 receiver))
        (kind (car (ts-packet-command-step packet byte regs)))
        (cancel (member-eq kind '(:reset :clear)))
        (commit (equal kind :commit))
        (next (ts-link-software-state-after row receiver regs transmitter))
        (append-token (equal (ts-link-packet-reply packet byte regs) '(1 #x80)))
        (launch (and (not active) (ts-launch-packet-p packet byte regs)))
        (next-tape (cond (cancel nil)
                         (commit (append tape (list (nth 5 row))))
                         (append-token (append tape (list (ts-service-token-from-append-registers regs))))
                         (t tape)))
        (next-cached (cond (cancel 0) (commit (loghead 7 (len tape))) (t cached)))
        (next-count (cond (cancel 0)
                         (active (1- remaining))
                         (launch (+ 265282 (ts-deadline-clocks cached (1- (len tape)))))
                         (t 0))))
  (list (car next) (cadr next) (caddr next) next-tape next-cached next-count
        (cons packet (nth 6 s)))))

(defun ts-sampled-clock-wire (pins s)
 (if (endp pins) nil
   (let ((next (ts-sampled-clock-step (car pins) s)))
     (cons (s14-wire-level (nth 2 next))
           (ts-sampled-clock-wire (cdr pins) next)))))

(defthmd ts-sampled-clock-step-has-the-stated-uart-transition
 (let ((after (ts-sampled-clock-step pin s))
       (uart (ts-link-software-state-after (ts-sampled-clock-interface pin s)
                   (nth 0 s) (nth 1 s) (nth 2 s))))
  (and (equal (nth 0 after) (car uart))
       (equal (nth 1 after) (cadr uart))
       (equal (nth 2 after) (caddr uart))))
 :hints (("Goal" :in-theory
  (union-theories '(ts-sampled-clock-step nth car-cons cdr-cons (:e zp) (:e nfix) (:e binary-+) (:e equal))
   (theory 'minimal-theory)))))

(local (defthmd ts-sampled-clock-the-first-two-elements-of-a-packet-row-are-its-pin-values
 (and (equal (car (ts-link-packet-row row tx)) (car row))
      (equal (cadr (ts-link-packet-row row tx)) (cadr row)))
 :hints (("Goal" :in-theory (enable ts-link-packet-row nth)))))

(defthmd ts-sampled-clock-the-uart-only-needs-the-token-when-it-replies-to-a-step
 (let* ((byte (nth 6 receiver))
        (packet (ts-link-packet-row a tx))
        (reply (ts-link-packet-reply packet byte regs)))
  (implies (and (equal packet (ts-link-packet-row b tx))
                (implies (equal (cadr reply) #x81) (equal (nth 5 a) (nth 5 b))))
    (equal (ts-link-software-state-after a receiver regs tx)
           (ts-link-software-state-after b receiver regs tx))))
 :hints (("Goal" :use ((:instance ts-sampled-clock-the-first-two-elements-of-a-packet-row-are-its-pin-values (row a))
                       (:instance ts-sampled-clock-the-first-two-elements-of-a-packet-row-are-its-pin-values (row b)))
    :in-theory (union-theories '(ts-link-software-state-after ts-link-command-events
       ts-link-reply-events ts-link-response-data car-cons cdr-cons (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-clock-current-controls-agree-p (pin prior model)
 (let* ((rst (car pin)) (rx (cadr pin))
        (env (ts-row-edge-env rst rx prior))
        (fitted (ts-service-canonical-core-row (ts-link-core-row rst rx env)))
        (ref (ts-sampled-clock-interface pin model))
        (packet (ts-link-packet-row ref (nth 2 model)))
        (reply (ts-link-packet-reply packet (nth 6 (nth 0 model)) (nth 1 model))))
   (and (bitp rst) (bitp rx) (ts-link-core-inputs-p env)
        (equal (ts-link-packet-row fitted (nth 2 model)) packet)
        (implies (equal (cadr reply) #x81) (equal (nth 5 fitted) (nth 5 ref))))))

(defun ts-sampled-clock-controls-agree-p (pins prior model)
 (if (endp pins) t
   (and (ts-sampled-clock-current-controls-agree-p (car pins) prior model)
        (ts-sampled-clock-controls-agree-p (cdr pins) (ts-row-state-after prior (car pins))
                                           (ts-sampled-clock-step (car pins) model)))))

(defthmd ts-sampled-clock-matched-controls-preserve-the-uart-state-and-pin
 (let* ((p (car pins)) (next (ts-sampled-clock-step p model)))
  (implies (and (consp pins) (ts-sampled-clock-current-controls-agree-p p prior model)
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
    (and (ts-link-agreement-p (cdr pins) (ts-row-state-after prior p)
                             (nth 0 next) (nth 1 next) (nth 2 next))
         (equal (ts-tx-pad-sample prior p) (s14-wire-level (nth 2 next))))))
 :hints (("Goal" :use (
     (:instance ts-sampled-clock-step-has-the-stated-uart-transition (pin (car pins)) (s model))
     (:instance ts-service-one-typed-edge-matches-the-canonical-protocol-step
        (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)))
     (:instance ts-sampled-clock-the-uart-only-needs-the-token-when-it-replies-to-a-step
        (a (ts-sampled-clock-interface (car pins) model))
        (b (ts-service-canonical-core-row
             (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior))))
        (receiver (nth 0 model)) (regs (nth 1 model)) (tx (nth 2 model))))
    :in-theory (union-theories '(ts-sampled-clock-current-controls-agree-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-matched-controls-establish-the-entire-reference-serial-wire
 (implies (and (ts-sampled-clock-controls-agree-p pins prior model)
               (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
    (equal (ts-tx-observed-wire pins prior) (ts-sampled-clock-wire pins model)))
 :hints (("Goal" :induct (ts-sampled-clock-controls-agree-p pins prior model)
    :in-theory (union-theories '((:induction ts-sampled-clock-controls-agree-p)
       ts-sampled-clock-controls-agree-p ts-tx-observed-wire ts-sampled-clock-wire
       endp car-cons cdr-cons (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
      (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-sampled-clock-matched-controls-preserve-the-uart-state-and-pin)
     :do-not '(preprocess) :do-not-induct t)))
