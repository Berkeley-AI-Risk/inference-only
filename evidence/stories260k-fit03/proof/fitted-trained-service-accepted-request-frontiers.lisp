; The independent countdown and the accepted request frontiers on the fitted trace.

(in-package "SV")

(include-book "fitted-trained-service-selection-and-waiting-wire"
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

(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))



(local (defthmd ts-sampled-a-zero-request-clock-has-the-idle-interface
 (implies (equal (nth 5 model) 0)
   (equal (ts-sampled-clock-interface pin model) (ts-service-model-core-row (car pin) (cadr pin) nil nil 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-interface posp
      (:e zp) (:e nfix) (:e equal) (:e integerp) (:e <))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-an-accepted-request-is-active-at-each-reached-clock-through-draw
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (env (ts-mp-env-at n pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (<= n (ts-lpos-request-draw-clock cached limit))
                (ts-nc-live-window-p n pins start))
   (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
        (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
        (ts-link-core-inputs-p env))))
 :hints (("Goal" :cases ((< n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
                         (<= n (+ 262144 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))))
    :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
      (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
      ts-service-the-edge-following-an-accepted-pre-scoring-prefix-has-defined-core-controls
      (:instance ts-service-the-reached-vocabulary-prefix-has-typed-active-and-noncommitting-controls
         (n (- n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))))
      (:instance ts-service-the-reached-accepted-mass-prefix-supplies-the-next-active-controls
         (n (- n (+ 262144 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))))))
    :in-theory (union-theories '(ts-service-core-idle-p ts-service-core-completion-p
       natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::inverse-of-+ acl2::distributivity-of-minus-over-+
       (:e natp) (:e equal) (:e <) (:e integerp) (:e binary-+))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-running-request-agrees-on-the-current-edge-before-completion
 (let* ((rst (car pin)) (rx (cadr pin))
        (env (ts-qn-env pin prior))
        (busy (svex-eval (ts-control-core-busy-form) env))
        (phase (svex-eval (ts-control-phase-form) env))
        (row (svex-eval (ts-settings-commit-row-field) env))
        (ref (ts-service-model-core-row rst rx t nil 0)))
  (implies (and (ts-qn-bits-p pin) (integerp (nth 5 model)) (< 1 (nth 5 model))
                (not (ts-service-core-idle-p busy phase))
                (not (ts-service-core-completion-p phase row))
                (ts-link-core-inputs-p env)
                (ts-service-binary-parser-inputs-p ref (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model)))
   (ts-sampled-clock-current-controls-agree-p pin prior model)))
 :hints (("Goal" :use (
     (:instance ts-service-the-transmitter-only-uses-the-token-on-a-completed-step
       (row (ts-service-model-core-row (car pin) (cadr pin) t nil 0))
       (byte (nth 6 (nth 0 model))) (regs (nth 1 model)) (transmitter (nth 2 model))))
   :in-theory (union-theories '(ts-sampled-clock-current-controls-agree-p ts-sampled-clock-interface
       ts-service-canonical-core-row ts-service-model-core-row ts-link-core-row ts-service-core-completion-p
       ts-qn-bits-p ts-qn-env posp natp acl2::nfix-when-natp nth car-cons cdr-cons
       (:e equal) (:e <) (:e integerp) (:e natp) (:e zp) (:e binary-+))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-an-idle-model-launch-is-the-accepted-fitted-step
 (let* ((pin (car pins))
        (rst (car pin)) (rx (cadr pin))
        (env (ts-qn-env pin prior))
        (receiver (nth 0 model)) (regs (nth 1 model)) (tx (nth 2 model)) (cached (nth 4 model)))
  (implies (and (consp pins) (ts-qn-bits-p pin)
                (equal (nth 5 model) 0)
                (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (equal (svex-eval (ts-control-phase-form) env) 0)
                (ts-launch-agreement pins prior receiver regs tx cached)
                (ts-sampled-clock-launches-p pin model))
   (ts-run-accepted-step-p rst rx prior receiver regs tx cached)))
 :hints (("Goal" :use (
    (:instance ts-sampled-a-zero-request-clock-has-the-idle-interface (pin (car pins)))
    (:instance ts-service-a-fitted-idle-clock-has-the-canonical-idle-row
       (rst (caar pins)) (rx (cadar pins)) (env (ts-qn-env (car pins) prior)))
    (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
       (env (ts-qn-env (car pins) prior)))
    (:instance ts-packet-model-effective-commit-row (env (ts-qn-env (car pins) prior))))
   :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-agreement ts-link-agreement-p
       ts-sampled-clock-launches-p ts-link-core-history-p ts-link-core-row ts-link-packet-row ts-service-model-core-row
       ts-qn-env ts-qn-bits-p unsigned-byte-p integer-range-p nth endp car-cons cdr-cons
       (:e nfix) (:e natp) (:e zp) (:e expt) (:e <) (:e binary-+)
       (:e equal) (:e integerp) (:e endp) (:e car) (:e cdr) (:e consp))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-clock-packet-kind (pin model)
 (let* ((receiver (nth 0 model)) (regs (nth 1 model)) (tx (nth 2 model))
        (row (ts-sampled-clock-interface pin model)))
  (car (ts-packet-command-step (ts-link-packet-row row tx) (nth 6 receiver) regs))))

(defthmd ts-sampled-clock-one-more-active-edge-consumes-one-request-clock
 (implies (and (posp (nth 5 model))
               (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
    (equal (nth 5 (ts-sampled-clock-step pin model)) (1- (nth 5 model))))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-packet-kind
       posp natp acl2::nfix-when-natp nth car-cons cdr-cons
       (:e zp) (:e natp) (:e binary-+) (:e <) (:e integerp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-reset-or-clear-empties-the-reference-request-and-tape
 (implies (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))
   (let ((after (ts-sampled-clock-step pin model)))
     (and (equal (nth 3 after) nil) (equal (nth 4 after) 0) (equal (nth 5 after) 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-packet-kind
       nth car-cons cdr-cons (:e zp) (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-model-launch-loads-the-fitted-request-length
 (let* ((cached (nth 4 model)) (tape (nth 3 model)) (limit (1- (len tape))))
  (implies (and (equal (nth 5 model) 0)
                (ts-sampled-clock-launches-p pin model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear)))
                (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
    (equal (nth 5 (ts-sampled-clock-step pin model)) (ts-lpos-request-commit-clock cached limit))))
 :hints (("Goal" :use ((:instance ts-sampled-clock-request-deadline-matches-the-fitted-count
        (cached (nth 4 model)) (limit (1- (len (nth 3 model))))))
   :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-packet-kind ts-sampled-clock-launches-p
       posp natp nth car-cons cdr-cons (:e nfix) (:e zp) (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))


(local (defthmd ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
 (implies (natp clear)
   (equal (append (append serial-prefix (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
                     (ts-fb-ticks 268288 0 (nthcdr clear pins)))
          (append serial-prefix (cons (list rst rx) (ts-fb-ticks (+ clear 268288) 0 pins)))))
 :hints (("Goal" :use (
    (:instance ts-tailframe-shift-ticks (n 268288) (j 0) (k clear))
    (:instance ts-tailframe-join (a clear) (b 268288) (k 0))
    (:instance ts-tailframe-append-associative
       (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
       (c (ts-fb-ticks 268288 0 (nthcdr clear pins)))))
  :in-theory (union-theories '(binary-append acl2::unicity-of-0 fix-of-number
    car-cons cdr-cons (:e endp) (:e consp) (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-a-live-accepted-prefix-supplies-typed-draw-words
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (clear (ts-kfinal-request-clearing-clock cached limit)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-nc-live-window-p (ts-lpos-request-draw-clock cached limit) pins start))
   (ts-last-ready-p (nthcdr clear pins) (ts-mp-state-at clear pins start))))
 :hints (("Goal" :use (
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))
       (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
    (:instance ts-service-the-sampler-is-idle-on-the-reached-vocabulary-entry
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-service-a-live-accepted-prefix-supplies-serial-controls-up-to-draw
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
       (clear (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
      (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 0 pins)))
      (prior (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
       (prefix (append serial-prefix (cons (list rst rx) (ts-fb-ticks (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) 0 pins))))
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (k 0)
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :in-theory (union-theories '(ts-last-ready-p ts-rng-words-p ts-lpos-launched-state
       ts-head-logit-replay-of-appended-history ts-ft-shifting-the-input-to-any-clock-preserves-its-observations ts-tailframe-zero
       ts-row-replay car-cons cdr-cons endp (:e endp) (:e consp) (:e car) (:e cdr)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0
       fix-of-number natp (:compound-recognizer acl2::natp-compound-recognizer)
       (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-an-accepted-draw-has-the-traced-generator-and-total
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (clear (ts-kfinal-request-clearing-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit))
        (tail (nthcdr clear pins)) (frame (ts-mp-state-at clear pins start))
        (draw-env (ts-mp-env-at 268288 tail frame)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p draw pins start))
   (and (natp clear) (equal draw (+ clear 268288))
        (ts-last-ready-p tail frame)
        (equal (svex-eval (ts-control-phase-form) draw-env) 5)
        (equal (svex-eval (ts-control-core-busy-form) draw-env) 0)
        (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) draw-env)))))
 :hints (("Goal" :use (
      ts-service-a-live-accepted-prefix-supplies-typed-draw-words
      (:instance ts-issue-the-request-entry-has-legal-start-and-limit
         (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
      (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))
         (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
      (:instance ts-service-the-scoring-prefix-attaches-the-trained-normalizer-frame
         (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-service-the-sampler-is-idle-on-the-reached-vocabulary-entry
         (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
         (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (n 268288)
         (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
         (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (j 4096)
         (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
         (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (j 0)
         (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
      (:instance ts-service-the-reached-trained-draw-entry-has-typed-sampler-controls
         (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
         (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
         (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                     (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :in-theory (union-theories '(natp acl2::fold-consts-in-+ acl2::commutativity-of-+
      acl2::commutativity-2-of-+ acl2::associativity-of-+ fix-of-number acl2::unicity-of-0
      (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-accepted-selection-frontier-has-the-original-busy-phase-and-row
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (draw (ts-lpos-request-draw-clock cached limit))
        (i (+ draw 66 n))
        (env (ts-mp-env-at i pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (<= n 1024) (ts-nc-live-window-p i pins start))
   (and (natp i)
        (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env))
        (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) env))
        (equal (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                      (svex-eval (ts-control-phase-form) env))
               (equal n 1024))
        (equal (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                            (svex-eval (ts-settings-commit-row-field) env))
               (equal n 1023)))))
 :hints (("Goal" :use (
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 66 n))
        (i (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     ts-service-an-accepted-draw-has-the-traced-generator-and-total
     (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
     (:instance ts-issue-the-request-entry-has-legal-start-and-limit
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (n (+ 268354 n))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (j (+ 268354 n))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     (:instance ts-service-a-reached-selection-clock-supplies-its-actual-command-geometry
        (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                    (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::commutativity-2-of-+
        acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0
        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
