; Derive parser-facing signal types throughout a reached pre-scoring instruction stream.
(in-package "SV")
(include-book "fitted-trained-request-sampler-idle-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-tailserial-payload-off-cross ()
 (svex-call '?* (list (svex-call '=== (list (ts-control-phase-form) 9)) 0 (ts-link-commit-payload))))
(defun ts-tailserial-sized-payload-off-cross ()
 (ts-product-clock-guarded '(4) (list (ts-control-phase-form)) (ts-tailserial-payload-off-cross)))
(local (ts-launch-verify ts-tailserial-checked-payload-off-cross (ts-tailserial-sized-payload-off-cross) (ts-tailphase-zero)))
(defthmd ts-tailserial-the-protocol-sees-a-zero-row-and-payload-outside-the-crossing-phase
 (let ((phase (svex-eval (ts-control-phase-form) env)))
  (implies (and (unsigned-byte-p 4 phase) (not (equal phase 9)))
     (and (equal (svex-eval (ts-settings-commit-row-field) env) 0) (equal (svex-eval (ts-link-commit-payload) env) 0))))
 :hints (("Goal" :use (ts-tailserial-checked-payload-off-cross
      (:instance ts-product-clock-defined-operands-select-the-term
         (sizes '(4)) (forms (list (ts-control-phase-form))) (body (ts-tailserial-payload-off-cross))))
   :in-theory (union-theories '(ts-tailserial-sized-payload-off-cross ts-tailserial-payload-off-cross ts-tailphase-zero ts-settings-commit-row-field
      ts-product-clock-defined-operands-p ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux ts-row-eval-of-integer
      car-cons cdr-cons endp (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e integerp) (:e member-equal) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
 (implies (and (unsigned-byte-p 1 (svex-eval (ts-control-core-busy-form) env))
       (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env)) (not (equal (svex-eval (ts-control-phase-form) env) 9)))
   (ts-link-core-inputs-p env))
 :hints (("Goal" :use (ts-tailserial-the-protocol-sees-a-zero-row-and-payload-outside-the-crossing-phase)
    :in-theory (union-theories '(ts-link-core-inputs-p ts-product-clock-defined-operands-p car-cons cdr-cons endp
        (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailserial-busy-forms
 (equal (ts-launch-observe :busy) (ts-control-core-busy-form))
 :hints (("Goal" :in-theory (union-theories '(ts-launch-observe ts-head-clock-field (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-tailserial-reached-clock
 (let ((env (ts-qn-env (car pins) prior)) (after (ts-row-state-after prior (car pins))))
  (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) env) 0))
    (and (ts-link-core-inputs-p env) (equal (svex-eval (ts-control-phase-form) (ts-qn-env q after)) 0))))
 :hints (("Goal" :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
      :use ((:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env (car pins) prior)))
       (:instance ts-tailphase-any-live-clock-with-the-program-before-vocabulary-scoring-keeps-the-sampler-idle (p (car pins)))
       (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase (env (ts-qn-env (car pins) prior))))
      :in-theory (union-theories '(ts-tailserial-busy-forms ts-engine-active-p ts-qn-env ts-control-live-phase-p ts-qn-bits-p ts-body-current
        endp (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailserial-all-clocks-of-the-pre-scoring-model-prefix-supply-the-serial-protocol-hypotheses
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (car pins) prior)) 0))
    (ts-link-core-history-p pins prior))
 :hints (("Goal" :induct (ts-run-induct s pins prior) :in-theory (union-theories '((:induction ts-run-induct)
       ts-run-before-head-p ts-run-contacts-p ts-link-core-history-p endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement (:instance ts-tailserial-reached-clock (q (cadr pins))))
      :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (ts-link-core-history-p pins prior))
      :in-theory (union-theories '(ts-qn-env endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tailserial-a-decoded-step-supplies-every-pre-scoring-clock-to-the-packet-parser
 (let* ((s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins after))
     (ts-link-core-history-p (cons (list rst rx) pins) prior)))
 :hints (("Goal" :use (ts-run-decoded-step-establishes-the-model-coordinate
     (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
     (:instance ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle (q (car pins)))
     (:instance ts-tailserial-all-clocks-of-the-pre-scoring-model-prefix-supply-the-serial-protocol-hypotheses
       (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (prior (ts-row-state-after prior (list rst rx)))))
   :expand ((ts-link-core-history-p (cons (list rst rx) pins) prior) (ts-link-core-history-p (list (list rst rx)) prior))
   :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-agreement bitops::unsigned-byte-p-of-loghead car-cons cdr-cons endp
       (:e consp) (:e nfix) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tailserial-protocol-qualification-of-adjacent-clock-histories
 (equal (ts-link-core-history-p (append a b) prior) (and (ts-link-core-history-p a prior) (ts-link-core-history-p b (ts-row-replay a prior))))
 :hints (("Goal" :induct (ts-row-replay a prior)
    :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-link-core-history-p binary-append car-cons cdr-cons endp
      (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))))
(local (defthmd ts-tailserial-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-tailserial-split
 (let ((to-score (ts-fb-ticks 424864 0 raw)) (scoring (ts-fb-ticks 264192 424864 raw)))
  (equal (ts-link-core-history-p (ts-fb-ticks 689056 0 raw) start)
         (and (ts-link-core-history-p to-score start) (ts-link-core-history-p scoring (ts-mp-state-at 424864 raw start)))))
 :hints (("Goal" :use ((:instance ts-tailserial-join-ticks (a 424864) (b 264192) (k 0) (pins raw))
     (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
          (a (ts-fb-ticks 424864 0 raw)) (b (ts-fb-ticks 264192 424864 raw)) (prior start))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 424864) (k 0) (pins raw) (prior start)))
   :expand ((ts-mp-state-at 0 raw start)) :in-theory (union-theories '((:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailserial-whole-history
 (let* ((launch-prior (ts-row-replay serial-prefix reset)) (launched (ts-row-state-after launch-prior (list rst rx)))
        (start (ts-row-replay body-prefix launched)) (prefix (append serial-prefix (cons (list rst rx) body-prefix)))
        (to-score (append body-prefix (ts-fb-ticks 424864 0 raw))))
  (implies (and (ts-link-core-history-p serial-prefix reset) (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached)
         (<= cached (loghead 7 (1- (nth 5 regs))))
         (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score) (ts-run-contacts-p to-score launched)
         (ts-link-core-history-p (ts-fb-ticks 264192 424864 raw) (ts-mp-state-at 424864 raw start)))
    (ts-link-core-history-p (append prefix (ts-fb-ticks 689056 0 raw)) reset)))
 :hints (("Goal" :use ((:instance ts-tailserial-a-decoded-step-supplies-every-pre-scoring-clock-to-the-packet-parser
      (pins (append body-prefix (ts-fb-ticks 424864 0 raw))) (prior (ts-row-replay serial-prefix reset))))
   :expand ((:free (p ps st) (ts-link-core-history-p (cons p ps) st)) (:free (p ps st) (ts-row-replay (cons p ps) st)))
   :in-theory (union-theories '(ts-tailserial-split ts-tailserial-protocol-qualification-of-adjacent-clock-histories ts-head-logit-replay-of-appended-history
      car-cons cdr-cons endp (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailserial-the-trained-token-and-generator-successor-need-no-pre-scoring-protocol-assumptions-after-the-accepted-step
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (launch-prior (ts-row-replay serial-prefix reset))
        (launched (ts-row-state-after launch-prior (list rst rx))) (start (ts-row-replay body-prefix launched))
        (prefix (append serial-prefix (cons (list rst rx) body-prefix))) (to-score (append body-prefix (ts-fb-ticks 424864 0 raw)))
        (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset))
        (cross (ts-mp-env-at 690145 raw start)) (after (ts-mp-state-at 690146 raw start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
      (ts-link-core-history-p (ts-fb-ticks 264192 424864 raw) (ts-mp-state-at 424864 raw start)) (unsigned-byte-p 7 pos)
      (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
      (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
      (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score) (ts-run-contacts-p to-score launched))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
         (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 689056 raw start))))))
 :hints (("Goal" :use (ts-tailphase-from-a-decoded-step-the-trained-token-and-generator-successor-use-the-idle-phase-supplied-by-launch
     (:instance ts-tailserial-whole-history (reset (ts-row-state-after powerup (list 0 first-rx)))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
