; Derive the idle sampler phase for pre-scoring histories from the accepted serial STEP edge.
(in-package "SV")
(include-book "fitted-trained-fifth-layer-to-generator-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-tailphase-before-head ()
 (svex-call '=== (list (svex-call '< (list (ts-launch-observe :pc) 99)) -1)))
(defun ts-tailphase-next-before-head ()
 (svex-call '?* (list (ts-tailphase-before-head) (ts-control-next-phase-form) 0)))
(local (ts-control-check 0 nil (ts-tailphase-next-before-head) 0 ts-tailphase-idle-before-head-fitted-equation))
(local (defthmd ts-tailphase-before-head-value
 (implies (and (integerp (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99))
   (equal (svex-eval (ts-tailphase-before-head) env) -1))
 :hints (("Goal" :use ((:instance ts-body-before-head-test (term (ts-launch-observe :pc)))
      (:instance ts-head-clock-eval-constant-test (form (svex-call '< (list (ts-launch-observe :pc) 99))) (n -1)))
    :in-theory (union-theories '(ts-tailphase-before-head (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailphase-any-live-clock-with-the-program-before-vocabulary-scoring-keeps-the-sampler-idle
 (let ((env (ts-qn-env p prior)) (after (ts-qn-env q (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-control-live-phase-p 0 nil env)
      (integerp (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99))
   (equal (svex-eval (ts-control-phase-form) after) 0)))
 :hints (("Goal" :use ((:instance ts-tailphase-idle-before-head-fitted-equation (env (ts-qn-env p prior)))
    (:instance ts-tailphase-before-head-value (env (ts-qn-env p prior)))
    (:instance ts-head-clock-eval-boolean-mux (test (ts-tailphase-before-head)) (yes (ts-control-next-phase-form)) (no 0) (env (ts-qn-env p prior)))
    (:instance ts-control-next-phase-is-observed-at-the-next-clock (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-tailphase-next-before-head ts-qn-bits-p ts-qn-env ts-head-clock-state-after-uses-the-two-pin-bits
        ts-row-eval-of-integer (:e member-equal) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-tailphase-idle-start-form ()
 (svex-call '?* (list (svex-call '=== (list (ts-control-phase-form) 0))
  (svex-call '?* (list (svex-call '=== (list (ts-control-core-busy-form) 0)) (ts-control-next-phase-form) 0)) 0)))
(defun ts-tailphase-zero () 0)
(local (ts-launch-verify ts-tailphase-no-busy-core-cannot-start-an-idle-sampler (ts-tailphase-idle-start-form) (ts-tailphase-zero)))
(local (defthmd ts-tailphase-idle-ports
 (implies (and (equal (svex-eval (ts-control-phase-form) env) 0) (equal (svex-eval (ts-control-core-busy-form) env) 0))
   (equal (svex-eval (ts-control-next-phase-form) env) 0))
 :hints (("Goal" :use (ts-tailphase-no-busy-core-cannot-start-an-idle-sampler)
   :in-theory (union-theories '(ts-tailphase-idle-start-form ts-tailphase-zero ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
       ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailphase-decoded-contacts
 (implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
  (let ((env (ts-row-edge-env rst rx prior))) (and (bitp rst) (bitp rx)
      (equal (svex-eval (ts-control-phase-form) env) 0) (equal (svex-eval (ts-control-core-busy-form) env) 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-packet-p ts-link-core-history-p ts-link-packet-row
      ts-link-core-row nth car-cons cdr-cons endp (:e endp) (:e zp) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle
 (implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
   (equal (svex-eval (ts-control-phase-form) (ts-qn-env q (ts-row-state-after prior (list rst rx)))) 0))
 :hints (("Goal" :use (ts-tailphase-decoded-contacts (:instance ts-tailphase-idle-ports (env (ts-row-edge-env rst rx prior)))
        (:instance ts-control-next-phase-is-observed-at-the-next-clock (next-rst (car q)) (next-rx (cadr q))))
    :in-theory (union-theories '(ts-qn-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-tailphase-first-pin (pins q) (if (consp pins) (car pins) q))
(local (defthmd ts-tailphase-program-counter
 (implies (and (ts-body-canonical-active-p (ts-body-state env)) (< (nth 2 (ts-body-state env)) 99)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (integerp (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99)))
 :hints (("Goal" :use (ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor)
   :in-theory (union-theories '(ts-engine-active-p ts-product-clock-defined-operands-p ts-body-cursor-order ts-body-cursor-forms
      ts-body-state unsigned-byte-p integer-range-p nth car-cons cdr-cons endp (:e zp) (:e binary-+) (:e expt) (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailphase-one-reached-clock
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
      (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
      (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0))
   (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin (cdr pins) q) (ts-row-state-after prior (car pins)))) 0))
 :hints (("Goal" :use ((:instance ts-tailphase-any-live-clock-with-the-program-before-vocabulary-scoring-keeps-the-sampler-idle
        (p (car pins)) (q (ts-tailphase-first-pin (cdr pins) q)))
     (:instance ts-tailphase-program-counter (env (ts-qn-env (car pins) prior))))
   :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   :in-theory (union-theories '(ts-control-live-phase-p ts-body-current ts-qn-bits-p ts-qn-env ts-tailphase-first-pin endp (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailphase-the-sampler-stays-idle-for-the-whole-model-prefix-before-scoring
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0))
   (equal (svex-eval (ts-control-phase-form) (ts-qn-env q (ts-row-replay pins prior))) 0))
 :hints (("Goal" :induct (ts-run-induct s pins prior) :in-theory (union-theories '((:induction ts-run-induct) ts-row-replay ts-tailphase-first-pin
       ts-run-before-head-p ts-run-contacts-p endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement ts-tailphase-one-reached-clock)
       :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (ts-row-replay pins prior))
       :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
 (let* ((s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins after))
    (equal (svex-eval (ts-control-phase-form) (ts-qn-env q (ts-row-replay pins after))) 0)))
 :hints (("Goal" :use (ts-run-decoded-step-establishes-the-model-coordinate
     (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (loghead 7 (1- (nth 5 regs)))))
     (:instance ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle (q (ts-tailphase-first-pin pins q)))
     (:instance ts-tailphase-the-sampler-stays-idle-for-the-whole-model-prefix-before-scoring
       (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (prior (ts-row-state-after prior (list rst rx)))))
   :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-agreement bitops::unsigned-byte-p-of-loghead (:e nfix) (:e natp) (:e integerp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailphase-original-clock
 (let* ((launched (ts-row-state-after launch-prior (list rst rx))) (start (ts-row-replay body-prefix launched))
        (to-score (append body-prefix (ts-fb-ticks 424864 0 raw))))
  (implies (and (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
       (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score)
       (ts-run-contacts-p to-score launched))
    (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0)))
 :hints (("Goal" :use ((:instance ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
      (prior launch-prior) (pins (append body-prefix (ts-fb-ticks 424864 0 raw))) (q (nth 424864 raw)))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 424864) (pins raw)
       (prior (ts-row-replay body-prefix (ts-row-state-after launch-prior (list rst rx))))))
   :expand ((:free (p st) (ts-mp-state-at 0 p st)))
   :in-theory (union-theories '(ts-head-logit-replay-of-appended-history ts-mp-env-at (:e natp) (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailphase-serial-launch-replay
 (equal (ts-row-replay (append serial-prefix (cons (list rst rx) body-prefix)) reset)
        (ts-row-replay body-prefix (ts-row-state-after (ts-row-replay serial-prefix reset) (list rst rx))))
 :hints (("Goal" :expand ((:free (st) (ts-row-replay (cons (list rst rx) body-prefix) st)))
    :in-theory (union-theories '(ts-head-logit-replay-of-appended-history car-cons cdr-cons endp (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-tailphase-from-a-decoded-step-the-trained-token-and-generator-successor-use-the-idle-phase-supplied-by-launch
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (launch-prior (ts-row-replay serial-prefix reset))
        (launched (ts-row-state-after launch-prior (list rst rx))) (start (ts-row-replay body-prefix launched))
        (prefix (append serial-prefix (cons (list rst rx) body-prefix))) (to-score (append body-prefix (ts-fb-ticks 424864 0 raw)))
        (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset))
        (cross (ts-mp-env-at 690145 raw start)) (after (ts-mp-state-at 690146 raw start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset) (unsigned-byte-p 7 pos)
      (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
      (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
      (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score) (ts-run-contacts-p to-score launched))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
         (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 689056 raw start))))))
 :hints (("Goal" :use ((:instance ts-tailphase-original-clock (launch-prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
       (:instance ts-tailframe-the-entire-690146-clock-tail-writes-the-trained-token-and-the-exact-random-generator-successor
          (prefix (append serial-prefix (cons (list rst rx) body-prefix)))))
   :in-theory (union-theories '(ts-tailphase-serial-launch-replay) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
