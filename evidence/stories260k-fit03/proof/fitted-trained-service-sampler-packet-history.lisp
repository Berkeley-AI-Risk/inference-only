; The reached sampler clocks and the independent packet and seed history.

(in-package "SV")

(include-book "fitted-trained-service-accepted-request-frontiers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (include-book "std/lists/nth" :dir :system))

(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))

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

(local (defthmd ts-service-draw-clock-has-the-indexed-pin-values
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))

(local (defthmd ts-service-two-draw-state-advances-are-indexed
 (implies (natp k)
   (equal (ts-row-state-after (ts-mp-state-at k pins prior) (list (car (nth k pins)) (cadr (nth k pins))))
          (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :use (
     (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n k))
     (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth k pins)) (prior (ts-mp-state-at k pins prior))))
   :in-theory (union-theories '(ts-last-indexed-slot-state-is-the-original-clock-state acl2::commutativity-of-+
        (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-service-the-reached-rotation-edge-has-typed-draw-words
 (let* ((draw (ts-mp-env-at 268288 pins prior))
        (rot (ts-mp-env-at 268289 pins prior)))
  (implies (and (ts-nc-live-window-p 268289 pins prior) (ts-last-ready-p pins prior)
                (equal (svex-eval (ts-control-phase-form) draw) 5)
                (equal (svex-eval (ts-control-core-busy-form) draw) 0))
   (and (equal (svex-eval (ts-control-phase-form) rot) 6)
        (equal (svex-eval (ts-control-core-busy-form) rot) 0)
        (ts-link-core-inputs-p rot)
        (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) rot))
        (unsigned-byte-p 64 (svex-eval (ts-draw-sum-word) rot)))))
 :hints (("Goal" :use (
      (:instance ts-service-draw-clock-has-the-indexed-pin-values (i 268288))
      (:instance ts-service-two-draw-state-advances-are-indexed (k 268288))
      (:instance ts-service-a-live-draw-sum-hands-off-typed-active-controls
        (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
        (next-rst (car (nth 268289 pins))) (next-rx (cadr (nth 268289 pins)))
        (prior (ts-mp-state-at 268288 pins prior)))
      (:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
        (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
        (next-rst (car (nth 268289 pins))) (next-rx (cadr (nth 268289 pins)))
        (prior (ts-mp-state-at 268288 pins prior))))
   :in-theory (union-theories '(ts-last-ready-p ts-last-observed-words ts-mp-env-at ts-qn-env
       ts-control-live-phase-p bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp)
       car-cons cdr-cons (:e car) (:e cdr) (:e equal) (:e <) (:e natp) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-reached-product-entry-has-active-controls-after-the-rotation
 (let* ((draw (ts-mp-env-at 268288 pins prior))
        (entry (ts-mp-env-at 268290 pins prior)))
  (implies (and (ts-nc-live-window-p 268290 pins prior) (ts-last-ready-p pins prior)
                (equal (svex-eval (ts-control-phase-form) draw) 5)
                (equal (svex-eval (ts-control-core-busy-form) draw) 0))
   (and (equal (svex-eval (ts-control-phase-form) entry) 7)
        (equal (svex-eval (ts-control-core-busy-form) entry) 0)
        (ts-link-core-inputs-p entry))))
 :hints (("Goal" :use (
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 268290) (i 268289))
      (:instance ts-service-draw-clock-has-the-indexed-pin-values (i 268289))
      (:instance ts-service-two-draw-state-advances-are-indexed (k 268289))
      ts-service-the-reached-rotation-edge-has-typed-draw-words
      (:instance ts-service-a-live-draw-rotation-hands-off-typed-active-controls
        (rst (car (nth 268289 pins))) (rx (cadr (nth 268289 pins)))
        (next-rst (car (nth 268290 pins))) (next-rx (cadr (nth 268290 pins)))
        (prior (ts-mp-state-at 268289 pins prior))))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-env ts-control-live-phase-p
        (:e equal) (:e <) (:e natp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-accepted-draw-and-product-clocks-have-active-serial-controls
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (draw (ts-lpos-request-draw-clock cached limit))
        (i (+ draw n))
        (env (ts-mp-env-at i pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (posp n) (<= n 66) (ts-nc-live-window-p i pins start))
   (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
        (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
        (ts-link-core-inputs-p env))))
 :hints (("Goal"
   :cases ((equal n 1) (equal n 2))
   :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) n))
        (i (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
    ts-service-an-accepted-draw-has-the-traced-generator-and-total
    (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (n (+ 268288 n))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (j (+ 268288 n))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
    (:instance ts-service-the-reached-rotation-edge-has-typed-draw-words
        (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                    (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
    (:instance ts-service-the-reached-product-entry-has-active-controls-after-the-rotation
        (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                    (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
    (:instance ts-service-reached-product-edge-uses-its-original-prefix-and-starting-draw
        (n (- n 2))
        (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                    (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :in-theory (union-theories '(natp posp acl2::commutativity-of-+ acl2::commutativity-2-of-+
        acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0
        ts-service-core-idle-p ts-service-core-completion-p
        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-packet-shape-is-independent-of-the-selected-token
 (equal (ts-link-packet-row (ts-service-model-core-row rst rx active complete token) tx)
        (ts-link-packet-row (ts-service-model-core-row rst rx active complete 0) tx))
 :hints (("Goal" :in-theory (union-theories '(ts-link-packet-row ts-service-model-core-row
                       nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd ts-service-selection-phase-observes-the-actual-row
 (implies (equal (svex-eval (ts-control-phase-form) env) 9)
   (equal (svex-eval (ts-settings-commit-row-field) env)
          (svex-eval (ts-sampler-current-row-form) env)))
 :hints (("Goal" :use ((:instance ts-head-clock-eval-constant-test (form (ts-control-phase-form)) (n 9))
                         (:instance ts-head-clock-eval-boolean-mux
                           (test (svex-call '=== (list (ts-control-phase-form) 9)))
                           (yes (ts-sampler-current-row-form)) (no 0)))
   :in-theory (union-theories '(ts-settings-commit-row-field (:e integerp) (:e member-equal) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-a-typed-selection-clock-has-defined-serial-controls
 (let* ((phase (svex-eval (ts-control-phase-form) env))
        (busy (svex-eval (ts-control-core-busy-form) env))
        (row (svex-eval (ts-settings-commit-row-field) env))
        (cancel (svex-eval (ts-control-cancel-form) env)))
  (implies (and (equal busy 0) (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row) (bitp cancel)
                (implies (and (equal cancel 0) (ts-service-core-completion-p phase row))
                  (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
   (ts-link-core-inputs-p env)))
 :hints (("Goal" :cases ((equal (svex-eval (ts-control-phase-form) env) 9)
                         (equal (svex-eval (ts-control-cancel-form) env) 1))
   :use (ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         ts-service-the-cancelled-crossing-edge-has-defined-serial-controls
         ts-wire-a-typed-live-crossing-with-a-defined-selected-token-supplies-serial-controls
         ts-cdf-commit-is-one-exactly-on-row-511
         ts-service-selection-phase-observes-the-actual-row)
   :in-theory (union-theories '(ts-control-live-phase-p ts-service-core-completion-p bitp
        (:e bitp) (:e unsigned-byte-p) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-completion-has-the-canonical-packet-shape
 (let* ((env (ts-qn-env pin prior))
        (fitted (ts-service-canonical-core-row (ts-link-core-row (car pin) (cadr pin) env)))
        (phase (svex-eval (ts-control-phase-form) env))
        (row (svex-eval (ts-settings-commit-row-field) env))
        (tx (nth 2 model)))
  (implies (and (equal (nth 5 model) 1) (ts-service-core-completion-p phase row))
   (equal (ts-link-packet-row fitted tx)
          (ts-link-packet-row (ts-sampled-clock-interface pin model) tx))))
 :hints (("Goal" :in-theory (union-theories '(ts-service-canonical-core-row ts-link-core-row
         ts-service-model-core-row ts-link-packet-row ts-sampled-clock-interface ts-qn-env
         ts-service-core-idle-p ts-service-core-completion-p nth car-cons cdr-cons
         (:e zp) (:e posp) (:e nfix) (:e binary-+) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local
 (fgl::def-fgl-thm ts-sampled-narrow-parser-tape-actions-match-the-decoder
 (let* ((rst (loghead 1 rst)) (rx (loghead 8 rx)) (valid (loghead 1 valid))
        (sending (loghead 1 sending)) (busy (loghead 1 busy))
        (phase (loghead 4 phase)) (row (loghead 9 row))
        (index (loghead 5 index)) (op (loghead 8 op))
        (lo (loghead 8 lo)) (hi (loghead 8 hi)) (crc (loghead 8 crc))
        (age (loghead 14 age)) (length (loghead 8 length))
        (out (ts-parser-edge-spec index op lo hi rx crc age length 0 0 valid sending busy rst phase row))
        (byte (if (equal valid 1) rx nil))
        (action (car (ts-uart-command-step rst byte sending busy phase row index op lo hi crc length)))
        (appendp (and (equal (nth 0 out) 1) (equal (nth 9 out) #x80))))
  (and (equal (nth 7 out)
              (cond ((member-eq action '(:reset :clear)) 0)
                    ((or appendp (eq action :commit)) (loghead 8 (+ 1 length)))
                    (t length)))
       (equal (and (equal (nth 0 out) 1) (equal (nth 9 out) #x81)) (eq action :commit))
       (implies appendp
         (and (< length 128) (equal busy 0) (equal phase 0)))
       (implies (ts-launch-packet-p (list rst 0 sending busy phase row)
                                    byte (list index op lo hi crc length age))
         (and (< 0 length) (<= length 128) (eq action :hold) (not appendp)))))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil
 :hints (("Goal" :in-theory (e/d (ts-parser-edge-spec ts-uart-command-step ts-launch-packet-p) ((acl2::tau-system)))))))

(local (defthmd ts-sampled-nth-simplifies-only-on-a-constructed-list
 (equal (nth n (cons x xs)) (if (zp n) x (nth (1- n) xs)))
 :hints (("Goal" :expand ((nth n (cons x xs))) :in-theory (enable nth)))))


(local (defthmd ts-sampled-zero-selection-is-car
 (equal (nth 0 x) (car x))
 :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd ts-sampled-missing-receiver-byte-does-not-change-the-command
 (implies (not (integerp byte))
   (equal (ts-uart-command-step rst byte sending busy phase row index op low high crc length)
          (ts-uart-command-step rst nil sending busy phase row index op low high crc length)))
 :hints (("Goal" :in-theory (union-theories '(ts-uart-command-step (:e integerp)) (theory 'minimal-theory))))))

(defthmd ts-sampled-parser-the-length-and-reply-match-the-reference-tape-action
 (let* ((packet (ts-link-packet-row row transmitter))
        (action (car (ts-packet-command-step packet byte regs)))
        (reply (ts-link-packet-reply packet byte regs))
        (appendp (equal reply '(1 #x80)))
        (length (nth 5 regs)))
  (implies (ts-service-binary-parser-inputs-p row byte regs transmitter)
   (and (equal (nth 5 (ts-packet-next-registers packet byte regs))
               (cond ((member-eq action '(:reset :clear)) 0)
                     ((or appendp (eq action :commit)) (loghead 8 (+ 1 length)))
                     (t length)))
        (equal (equal reply '(1 #x81)) (eq action :commit))
        (implies appendp
          (and (< length 128) (equal (nth 2 row) 0) (equal (nth 3 row) 0))))))
 :hints (("Goal"  :use (
       (:instance ts-sampled-missing-receiver-byte-does-not-change-the-command
         (rst (nth 0 row)) (sending (caar transmitter)) (busy (nth 2 row))
         (phase (nth 3 row)) (row (nth 4 row)) (index (nth 0 regs))
         (op (nth 1 regs)) (low (nth 2 regs)) (high (nth 3 regs))
         (crc (nth 4 regs)) (length (nth 5 regs)))
       (:instance ts-sampled-narrow-parser-tape-actions-match-the-decoder
         (rst (nth 0 row)) (rx (if (integerp byte) byte 0)) (valid (if (integerp byte) 1 0))
         (sending (caar transmitter)) (busy (nth 2 row)) (phase (nth 3 row)) (row (nth 4 row))
         (index (nth 0 regs)) (op (nth 1 regs)) (lo (nth 2 regs)) (hi (nth 3 regs))
         (crc (nth 4 regs)) (length (nth 5 regs)) (age (nth 6 regs))))
    :in-theory (union-theories '(ts-link-packet-row ts-packet-command-step ts-packet-next-registers
        ts-packet-model-next ts-packet-model-counters ts-link-packet-reply ts-link-reply-pair
        ts-service-binary-parser-inputs-p acl2::loghead-identity bitp
        ts-sampled-nth-simplifies-only-on-a-constructed-list ts-sampled-zero-selection-is-car car-cons cdr-cons
        (:e zp) (:e unsigned-byte-p) (:e binary-+) (:e loghead) (:e logand) (:e equal) (:e member-equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-hardware-uart-agreement-types-the-independent-parser
 (implies (and (ts-qn-bits-p pin)
               (ts-link-agreement-p (cons pin rest) prior (nth 0 model) (nth 1 model) (nth 2 model)))
    (ts-service-binary-parser-inputs-p (ts-service-model-core-row (car pin) (cadr pin) active complete token)
          (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model)))
 :hints (("Goal"
   :use ((:instance ts-uart-reference-byte-is-present-on-the-valid-clock (s (s14-fitted-receiver-view prior))))
   :in-theory (union-theories '(ts-link-agreement-p ts-service-binary-parser-inputs-p ts-qn-bits-p
      ts-service-model-core-row ts-packet-model-state ts-parser-registers-defined-p ts-link-transmitter-typed-p ts-tx-view
      ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one s14-rxp s14-rx-widths
      svexlist-eval endp nth car-cons cdr-cons (:e ts-parser-register-fields) (:e ts-parser-register-forms)
      (:e ts-tx-fields-at) (:e append) (:e zp) (:e consp) (:e endp) (:e natp) (:e nfix)
      (:e binary-+) (:e equal) (:e cons) (:e car) (:e cdr) (:e unsigned-byte-p) (:e bitp))
         (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-matched-packet-shape-fixes-cancel-before-token
 (let* ((tx (nth 2 model)) (env (ts-qn-env pin prior))
        (fitted (ts-service-canonical-core-row (ts-link-core-row (car pin) (cadr pin) env))))
  (implies (and (ts-qn-bits-p pin)
                (ts-link-agreement-p (cons pin rest) prior (nth 0 model) (nth 1 model) tx)
                (unsigned-byte-p 1 (svex-eval (ts-control-core-busy-form) env))
                (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env))
                (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) env))
                (equal (ts-link-packet-row fitted tx)
                       (ts-link-packet-row (ts-sampled-clock-interface pin model) tx)))
    (equal (svex-eval (ts-control-cancel-form) env)
       (if (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear)) 1 0))))
 :hints (("Goal" :use ((:instance ts-service-the-cancel-decision-is-available-before-the-response-token
                     (pins (cons pin rest)) (receiver (nth 0 model))
                     (regs (nth 1 model)) (transmitter (nth 2 model))))
   :in-theory (union-theories '(ts-sampled-clock-packet-kind car-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-clock-packets (pins model)
 (if (endp pins) nil
    (cons (ts-link-packet-row (ts-sampled-clock-interface (car pins) model) (nth 2 model))
          (ts-sampled-clock-packets (cdr pins) (ts-sampled-clock-step (car pins) model)))))

(defthmd ts-sampled-clock-a-matched-edge-preserves-the-decoded-command
 (let* ((pin (car pins))
        (env (ts-row-edge-env (car pin) (cadr pin) prior))
        (tx (nth 2 model))
        (regs (nth 1 model))
        (byte (nth 6 (nth 0 model)))
        (ref (ts-link-packet-row (ts-sampled-clock-interface pin model) tx))
        (raw (ts-packet-control-row (car pin) (cadr pin) env)))
   (implies (and (ts-sampled-clock-current-controls-agree-p pin prior model)
          (ts-link-agreement-p pins prior (nth 0 model) regs tx))
      (and (equal (ts-packet-command-step raw byte regs) (ts-packet-command-step ref byte regs))
           (equal (ts-packet-next-registers raw byte regs) (ts-packet-next-registers ref byte regs)))))
 :hints (("Goal" :use (
         (:instance ts-sampled-clock-canonical-sampler-controls-preserve-each-seed-action
           (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior)))
           (tx (nth 2 model)) (byte (nth 6 (nth 0 model))) (regs (nth 1 model)))
         (:instance ts-service-the-register-update-uses-the-canonical-core-row
           (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior)))
           (tx (nth 2 model)) (byte (nth 6 (nth 0 model))) (regs (nth 1 model)))
         (:instance ts-link-three-core-controls-and-transmitter-supply-the-command-row
           (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
   :in-theory (union-theories '(ts-sampled-clock-current-controls-agree-p ts-link-agreement-p
       (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-packet-row-and-step-use-the-input-pin-values
 (let* ((row (ts-sampled-clock-interface pin model))
        (packet (ts-link-packet-row row (nth 2 model)))
        (next (ts-sampled-clock-step pin model)))
   (and (equal (nth 0 packet) (car pin))
        (equal (nth 1 packet) (cadr pin))
        (equal (nth 0 next) (ts-uart-next-receiver (car pin) (cadr pin) (nth 0 model)))
        (equal (nth 1 next) (ts-packet-next-registers packet (nth 6 (nth 0 model)) (nth 1 model)))
        (equal (nth 6 next) (cons packet (nth 6 model)))))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-interface
       ts-link-software-state-after ts-link-packet-row ts-service-model-core-row
       nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-qualified-packet-histories-decode-identical-seed-steps
 (implies (and (ts-sampled-clock-controls-agree-p pins prior model)
               (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
   (equal (ts-packet-reference-steps (ts-packet-control-rows pins prior) (nth 0 model) (nth 1 model))
          (ts-packet-reference-steps (ts-sampled-clock-packets pins model) (nth 0 model) (nth 1 model))))
 :hints (("Goal" :induct (ts-sampled-clock-controls-agree-p pins prior model)
    :in-theory (union-theories '((:induction ts-sampled-clock-controls-agree-p)
       ts-sampled-clock-controls-agree-p ts-sampled-clock-packets ts-packet-control-rows
       ts-packet-reference-steps endp car-cons cdr-cons (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
      (theory 'minimal-theory))
    :do-not '(preprocess))
   ("Subgoal *1/2" :use (
       ts-sampled-clock-matched-controls-preserve-the-uart-state-and-pin
       ts-sampled-clock-a-matched-edge-preserves-the-decoded-command
       (:instance ts-sampled-clock-the-packet-row-and-step-use-the-input-pin-values (pin (car pins))))
      :in-theory (union-theories '(ts-sampled-clock-controls-agree-p ts-sampled-clock-packets ts-packet-control-rows
           ts-packet-control-row ts-packet-reference-steps endp nth car-cons cdr-cons
           (:e zp) (:e binary-+) (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
        (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-clock-final (pins model)
 (if (endp pins) model
    (ts-sampled-clock-final (cdr pins) (ts-sampled-clock-step (car pins) model))))

(defthmd ts-sampled-clock-final-history-reverses-to-the-original-packet-order
 (equal (revappend (nth 6 (ts-sampled-clock-final pins model)) tail)
        (revappend (nth 6 model) (append (ts-sampled-clock-packets pins model) tail)))
 :hints (("Goal" :induct (ts-sampled-clock-final pins model)
    :in-theory (union-theories '((:induction ts-sampled-clock-final) ts-sampled-clock-final
       ts-sampled-clock-packets revappend binary-append ts-sampled-clock-the-packet-row-and-step-use-the-input-pin-values
       endp car-cons cdr-cons (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
      (theory 'minimal-theory)))))

(defthmd ts-sampled-clock-final-history-is-a-list-from-the-empty-start
 (implies (true-listp (nth 6 model))
  (true-listp (nth 6 (ts-sampled-clock-final pins model))))
 :hints (("Goal" :induct (ts-sampled-clock-final pins model)
    :in-theory (union-theories '((:induction ts-sampled-clock-final) ts-sampled-clock-final true-listp
        ts-sampled-clock-the-packet-row-and-step-use-the-input-pin-values
        endp car-cons cdr-cons (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
      (theory 'minimal-theory)))))

(local (defthmd ts-sampled-clock-the-packet-trace-is-a-true-list
  (true-listp (ts-sampled-clock-packets pins model))
  :hints (("Goal" :induct (ts-sampled-clock-packets pins model)
      :in-theory (enable ts-sampled-clock-packets)))))

(local (defthmd ts-sampled-clock-empty-reverse-prefix-keeps-the-tail
  (equal (revappend nil tail) tail)
  :hints (("Goal" :expand ((revappend nil tail)) :in-theory (enable revappend)))))

(defthmd ts-sampled-clock-from-start-records-exactly-the-reference-packets
 (equal (reverse (nth 6 (ts-sampled-clock-final pins (ts-sampled-clock-start))))
        (ts-sampled-clock-packets pins (ts-sampled-clock-start)))
 :hints (("Goal" :use (
       (:instance ts-sampled-clock-final-history-reverses-to-the-original-packet-order
          (model (ts-sampled-clock-start)) (tail nil))
       (:instance ts-sampled-clock-final-history-is-a-list-from-the-empty-start (model (ts-sampled-clock-start))))
    :in-theory (union-theories '(reverse acl2::append-to-nil ts-sampled-clock-the-packet-trace-is-a-true-list
       ts-sampled-clock-empty-reverse-prefix-keeps-the-tail
       true-listp nth car-cons cdr-cons (:e ts-sampled-clock-start) (:e revappend) (:e stringp)
       (:e true-listp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-matched-controls-establish-fitted-serial-qualification
 (implies (ts-sampled-clock-controls-agree-p pins prior model)
    (ts-link-core-history-p pins prior))
 :hints (("Goal" :induct (ts-sampled-clock-controls-agree-p pins prior model)
   :in-theory (union-theories '((:induction ts-sampled-clock-controls-agree-p)
       ts-sampled-clock-controls-agree-p ts-sampled-clock-current-controls-agree-p ts-link-core-history-p
       endp car-cons cdr-cons (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
      (theory 'minimal-theory)))))

(defthmd ts-sampled-clock-reference-generator-matches-the-fitted-serial-evidence
 (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
        (model (ts-sampled-clock-start))
        (end (ts-sampled-clock-final pins model)))
    (implies (and (bitp first-rx) (ts-sampled-clock-controls-agree-p pins start model)
                  (ts-link-agreement-p pins start (nth 0 model) (nth 1 model) (nth 2 model)))
      (equal (ts-packet-generator-words (reverse (nth 6 end)))
             (ts-history-words-from-reset pins start))))
 :hints (("Goal" :use (
        ts-link-independent-protocol-gives-the-wire-and-service-rows-after-reset
        ts-sampled-clock-from-start-records-exactly-the-reference-packets
        (:instance ts-sampled-clock-matched-controls-establish-fitted-serial-qualification
             (prior (ts-row-state-after powerup (list 0 first-rx))) (model (ts-sampled-clock-start)))
        (:instance ts-sampled-clock-qualified-packet-histories-decode-identical-seed-steps
             (prior (ts-row-state-after powerup (list 0 first-rx))) (model (ts-sampled-clock-start))))
   :in-theory (union-theories '(ts-history-words-from-reset ts-packet-generator-words ts-packet-seed-actions
       nth car-cons cdr-cons (:e zp) (:e binary-+) (:e ts-sampled-clock-start) (:e acl2::tp-rx-reset) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
