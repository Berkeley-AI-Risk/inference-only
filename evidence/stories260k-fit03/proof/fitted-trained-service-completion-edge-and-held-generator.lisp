; A sampled completion uses the same token as the independent service,

; even when the incoming reset or CLEAR decision can still cancel that edge.

(in-package "SV")

(include-book "fitted-trained-service-sampler-packet-history"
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

(defthmd ts-sampled-clock-packet-row-has-the-countdown-shape
 (let* ((remaining (nfix (nth 5 model)))
        (tx (nth 2 model)))
  (equal (ts-link-packet-row (ts-sampled-clock-interface pin model) tx)
         (ts-link-packet-row (ts-service-model-core-row (car pin) (cadr pin) (posp remaining) (equal remaining 1) 0) tx)))
 :hints (("Goal" :use
       ((:instance ts-sampled-clock-packet-shape-is-independent-of-the-selected-token
         (rst (car pin)) (rx (cadr pin)) (tx (nth 2 model))
         (active (posp (nfix (nth 5 model)))) (complete (equal (nfix (nth 5 model)) 1))
         (token (if (and (equal (nfix (nth 5 model)) 1)
                  (not (member-eq
                      (car (ts-packet-command-step
                         (ts-link-packet-row (ts-service-model-core-row (car pin) (cadr pin)
                                     (posp (nfix (nth 5 model))) (equal (nfix (nth 5 model)) 1) 0) (nth 2 model))
                         (nth 6 (nth 0 model)) (nth 1 model))) '(:reset :clear))))
                  (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) (nth 3 model)
                         (ts-packet-generator-words (reverse (nth 6 model))))) 0))))
       :in-theory (union-theories '(ts-sampled-clock-interface) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-reference-completion-is-cancel-or-commit
 (implies (equal (nth 5 model) 1)
   (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear :commit)))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-packet-kind
        ts-sampled-clock-packet-row-has-the-countdown-shape
        ts-service-model-core-row ts-link-packet-row ts-packet-command-step ts-uart-command-step
        ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons (:e member-equal) (:e zp) (:e posp) (:e nfix) (:e binary-+) (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-active-markers-determine-the-canonical-packet
 (let* ((env (ts-qn-env pin prior))
        (fitted (ts-service-canonical-core-row (ts-link-core-row (car pin) (cadr pin) env)))
        (busy (svex-eval (ts-control-core-busy-form) env))
        (phase (svex-eval (ts-control-phase-form) env))
        (row (svex-eval (ts-settings-commit-row-field) env))
        (tx (nth 2 model))
        (count (nth 5 model)))
  (implies (and (posp count)
                (not (ts-service-core-idle-p busy phase))
                (equal (ts-service-core-completion-p phase row) (equal count 1)))
   (equal (ts-link-packet-row fitted tx)
          (ts-link-packet-row (ts-sampled-clock-interface pin model) tx))))
 :hints (("Goal" :use ((:instance ts-sampled-clock-packet-row-has-the-countdown-shape))
   :in-theory (union-theories '(ts-service-canonical-core-row ts-link-core-row
         ts-service-model-core-row ts-link-packet-row ts-qn-env posp natp nfix acl2::nfix-when-natp
         ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
         (:e zp) (:e nfix) (:e natp) (:e binary-+) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local
 (fgl::def-fgl-thm ts-sampled-narrow-parser-token-status-exactly-identifies-commit
 (let* ((rst (loghead 1 rst)) (rx (loghead 8 rx)) (valid (loghead 1 valid))
        (sending (loghead 1 sending)) (busy (loghead 1 busy))
        (phase (loghead 4 phase)) (row (loghead 9 row))
        (index (loghead 5 index)) (op (loghead 8 op))
        (lo (loghead 8 lo)) (hi (loghead 8 hi)) (crc (loghead 8 crc))
        (age (loghead 14 age)) (length (loghead 8 length))
        (out (ts-parser-edge-spec index op lo hi rx crc age length 0 0 valid sending busy rst phase row))
        (byte (if (equal valid 1) rx nil))
        (action (car (ts-uart-command-step rst byte sending busy phase row index op lo hi crc length))))
  (equal (equal (nth 9 out) #x81) (eq action :commit)))
 :counterexample-analysis-enabledp nil :skip-vacuity-check t :rule-classes nil
 :hints (("Goal" :in-theory (e/d (ts-parser-edge-spec ts-uart-command-step ts-launch-packet-p) ((acl2::tau-system)))))))

(defthmd ts-sampled-parser-a-token-status-requires-a-commit-action
 (let* ((packet (ts-link-packet-row row transmitter))
        (action (car (ts-packet-command-step packet byte regs)))
        (reply (ts-link-packet-reply packet byte regs)))
  (implies (and (ts-service-binary-parser-inputs-p row byte regs transmitter) (equal (cadr reply) #x81))
           (equal action :commit)))
 :hints (("Goal" :use (
       (:instance ts-sampled-missing-receiver-byte-does-not-change-the-command
         (rst (nth 0 row)) (sending (caar transmitter)) (busy (nth 2 row))
         (phase (nth 3 row)) (row (nth 4 row)) (index (nth 0 regs))
         (op (nth 1 regs)) (low (nth 2 regs)) (high (nth 3 regs))
         (crc (nth 4 regs)) (length (nth 5 regs)))
       (:instance ts-sampled-narrow-parser-token-status-exactly-identifies-commit
         (rst (nth 0 row)) (rx (if (integerp byte) byte 0)) (valid (if (integerp byte) 1 0))
         (sending (caar transmitter)) (busy (nth 2 row)) (phase (nth 3 row)) (row (nth 4 row))
         (index (nth 0 regs)) (op (nth 1 regs)) (lo (nth 2 regs)) (hi (nth 3 regs))
         (crc (nth 4 regs)) (length (nth 5 regs)) (age (nth 6 regs))))
    :in-theory (union-theories '(ts-link-packet-row ts-packet-command-step ts-link-packet-reply ts-link-reply-pair
        ts-service-binary-parser-inputs-p acl2::loghead-identity bitp
        ts-sampled-nth-simplifies-only-on-a-constructed-list ts-sampled-zero-selection-is-car car-cons cdr-cons
        (:e zp) (:e unsigned-byte-p) (:e binary-+) (:e loghead) (:e logand) (:e equal) (:e member-equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-active-selection-edge-has-typed-serial-inputs
 (let* ((env (ts-qn-env pin prior))
        (busy (svex-eval (ts-control-core-busy-form) env))
        (phase (svex-eval (ts-control-phase-form) env))
        (row (svex-eval (ts-settings-commit-row-field) env))
        (count (nth 5 model)))
   (implies (and (ts-qn-bits-p pin)
              (ts-link-agreement-p (cons pin rest) prior (nth 0 model) (nth 1 model) (nth 2 model))
              (posp count) (equal busy 0) (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
              (not (ts-service-core-idle-p busy phase))
              (equal (ts-service-core-completion-p phase row) (equal count 1))
              (implies (and (equal count 1) (equal (svex-eval (ts-control-cancel-form) env) 0))
                 (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
     (ts-link-core-inputs-p env)))
 :hints (("Goal" :use (
    ts-sampled-clock-active-markers-determine-the-canonical-packet
    ts-sampled-clock-matched-packet-shape-fixes-cancel-before-token
    (:instance ts-service-a-typed-selection-clock-has-defined-serial-controls (env (ts-qn-env pin prior))))
   :in-theory (union-theories '((:e unsigned-byte-p) (:e equal) (:e bitp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-visible-token-status-excludes-cancellation
 (implies (and (ts-service-binary-parser-inputs-p (ts-sampled-clock-interface pin model)
                  (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model))
               (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear)))
  (not (equal (cadr (ts-link-packet-reply
      (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model))
      (nth 6 (nth 0 model)) (nth 1 model))) #x81)))
 :hints (("Goal" :use (
      (:instance ts-sampled-parser-a-token-status-requires-a-commit-action
       (row (ts-sampled-clock-interface pin model)) (transmitter (nth 2 model))
       (byte (nth 6 (nth 0 model))) (regs (nth 1 model))))
   :in-theory (union-theories '(ts-sampled-clock-packet-kind (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-reference-interface-has-the-parser-types
 (implies (and (ts-qn-bits-p pin)
               (ts-link-agreement-p (cons pin rest) prior (nth 0 model) (nth 1 model) (nth 2 model)))
  (ts-service-binary-parser-inputs-p (ts-sampled-clock-interface pin model)
           (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model)))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-hardware-uart-agreement-types-the-independent-parser
       (active (posp (nfix (nth 5 model)))) (complete (equal (nfix (nth 5 model)) 1))
       (token (if (and (equal (nfix (nth 5 model)) 1)
                  (not (member-eq
                      (car (ts-packet-command-step
                         (ts-link-packet-row (ts-service-model-core-row (car pin) (cadr pin)
                                     (posp (nfix (nth 5 model))) (equal (nfix (nth 5 model)) 1) 0) (nth 2 model))
                         (nth 6 (nth 0 model)) (nth 1 model))) '(:reset :clear))))
                  (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) (nth 3 model)
                         (ts-packet-generator-words (reverse (nth 6 model))))) 0))))
   :in-theory (union-theories '(ts-sampled-clock-interface) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-visible-token-replies-use-the-fitting-completion-marker
 (implies (and (ts-service-binary-parser-inputs-p (ts-sampled-clock-interface pin model)
                 (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model))
               (equal (cadr (ts-link-packet-reply
                         (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model))
                         (nth 6 (nth 0 model)) (nth 1 model))) #x81))
    (equal (nth 5 model) 1))
 :hints (("Goal" :use (
      (:instance ts-service-the-transmitter-only-uses-the-token-on-a-completed-step
        (row (ts-sampled-clock-interface pin model)) (transmitter (nth 2 model))
        (byte (nth 6 (nth 0 model))) (regs (nth 1 model))))
   :in-theory (union-theories '(ts-sampled-clock-interface ts-service-model-core-row
       ts-service-core-completion-p nfix ts-sampled-nth-simplifies-only-on-a-constructed-list
       (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-selection-edge-refines-the-independent-service
 (let* ((env (ts-qn-env pin prior))
        (busy (svex-eval (ts-control-core-busy-form) env))
        (phase (svex-eval (ts-control-phase-form) env))
        (row (svex-eval (ts-settings-commit-row-field) env))
        (token (svex-eval (ts-cdf-tape-payload) env))
        (count (nth 5 model))
        (ref (ts-sampled-clock-interface pin model)))
   (implies (and (ts-qn-bits-p pin)
              (ts-link-agreement-p (cons pin rest) prior (nth 0 model) (nth 1 model) (nth 2 model))
              (posp count) (equal busy 0) (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
              (not (ts-service-core-idle-p busy phase))
              (equal (ts-service-core-completion-p phase row) (equal count 1))
              (implies (and (equal count 1) (equal (svex-eval (ts-control-cancel-form) env) 0))
                 (and (unsigned-byte-p 9 token) (equal token (nth 5 ref)))))
     (ts-sampled-clock-current-controls-agree-p pin prior model)))
 :hints (("Goal" :use (
    ts-sampled-clock-active-markers-determine-the-canonical-packet
    ts-sampled-clock-matched-packet-shape-fixes-cancel-before-token
    ts-sampled-clock-an-active-selection-edge-has-typed-serial-inputs
    ts-sampled-clock-the-reference-interface-has-the-parser-types
    ts-sampled-clock-visible-token-status-excludes-cancellation
    ts-sampled-clock-visible-token-replies-use-the-fitting-completion-marker)
   :in-theory (union-theories '(ts-sampled-clock-current-controls-agree-p ts-qn-bits-p ts-qn-env
      ts-service-canonical-core-row ts-service-model-core-row ts-link-core-row
      ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
      (:e unsigned-byte-p) (:e zp) (:e binary-+) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-ordinary-running-edge-holds-the-generator
 (implies (and (integerp (nth 5 model)) (< 1 (nth 5 model))
               (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
   (equal (ts-sampled-clock-packet-kind pin model) :hold))
 :hints (("Goal" :use (ts-sampled-clock-packet-row-has-the-countdown-shape)
   :in-theory (union-theories '(ts-sampled-clock-packet-kind ts-service-model-core-row
      ts-link-packet-row ts-packet-command-step ts-uart-command-step posp nfix
      ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
      (:e zp) (:e nfix) (:e posp) (:e binary-+) (:e member-equal) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-ordinary-running-edges-preserve-tape-and-cache
 (implies (and (integerp (nth 5 model)) (< 1 (nth 5 model))
               (ts-service-binary-parser-inputs-p (ts-sampled-clock-interface pin model)
                      (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model))
               (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
   (and (equal (nth 3 (ts-sampled-clock-step pin model)) (nth 3 model))
        (equal (nth 4 (ts-sampled-clock-step pin model)) (nth 4 model))
        (equal (nth 5 (ts-sampled-clock-step pin model)) (1- (nth 5 model)))))
 :hints (("Goal" :use (
        ts-sampled-clock-an-ordinary-running-edge-holds-the-generator
        ts-sampled-clock-one-more-active-edge-consumes-one-request-clock
        (:instance ts-sampled-parser-the-length-and-reply-match-the-reference-tape-action
           (row (ts-sampled-clock-interface pin model))
           (byte (nth 6 (nth 0 model))) (regs (nth 1 model)) (transmitter (nth 2 model))))
   :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-packet-kind
        ts-sampled-clock-interface ts-service-model-core-row posp nfix
        ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
        (:e zp) (:e nfix) (:e posp) (:e binary-+) (:e member-equal) (:e equal))
    (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-command-replay (rows receiver regs pending seed words)
 (if (endp rows) (list receiver regs pending seed words)
    (let* ((row (car rows))
           (byte (nth 6 receiver))
           (step (ts-packet-command-step row byte regs))
           (action (ts-settings-action step pending)))
      (ts-sampled-command-replay
          (cdr rows)
          (ts-uart-next-receiver (nth 0 row) (nth 1 row) receiver)
          (ts-packet-next-registers row byte regs)
          (ts-settings-next-payload step pending)
          (ts-rng-configuration-after action seed)
          (ts-rng-generator-after action seed words)))))

(defthmd ts-sampled-command-replay-computes-the-same-generator-words
 (equal (nth 4 (ts-sampled-command-replay rows receiver regs pending seed words))
        (cadr (ts-rng-replay-actions (ts-settings-actions
                (ts-packet-reference-steps rows receiver regs) pending) seed words)))
 :hints (("Goal" :induct (ts-sampled-command-replay rows receiver regs pending seed words)
   :in-theory (union-theories '((:induction ts-sampled-command-replay) ts-sampled-command-replay
       ts-packet-reference-steps ts-settings-actions ts-rng-replay-actions endp car-cons cdr-cons
       nth (:e zp) (:e binary-+) (:e equal) (:e car) (:e cdr) (:e consp) (:e endp))
      (theory 'minimal-theory))
   :do-not '(preprocess))))

(defthmd ts-sampled-command-replay-composes-over-adjacent-packet-histories
 (let ((middle (ts-sampled-command-replay first receiver regs pending seed words)))
   (equal (ts-sampled-command-replay (append first rest) receiver regs pending seed words)
          (ts-sampled-command-replay rest (nth 0 middle) (nth 1 middle) (nth 2 middle) (nth 3 middle) (nth 4 middle))))
 :hints (("Goal" :induct (ts-sampled-command-replay first receiver regs pending seed words)
    :in-theory (union-theories '((:induction ts-sampled-command-replay) ts-sampled-command-replay binary-append
       endp car-cons cdr-cons nth (:e zp) (:e binary-+) (:e equal) (:e car) (:e cdr) (:e consp) (:e endp))
      (theory 'minimal-theory))
    :do-not '(preprocess))))

(local (defthmd ts-sampled-replay-nth-selects-only-constructed-lists
 (equal (nth n (cons x xs)) (if (zp n) x (nth (1- n) xs)))
 :hints (("Goal" :expand ((nth n (cons x xs))) :in-theory (enable nth)))))

(local (defun ts-sampled-command-clock-induction (pins model pending seed words)
 (if (endp pins) (list model pending seed words)
    (let* ((row (ts-link-packet-row (ts-sampled-clock-interface (car pins) model) (nth 2 model)))
           (step (ts-packet-command-step row (nth 6 (nth 0 model)) (nth 1 model)))
           (action (ts-settings-action step pending)))
      (ts-sampled-command-clock-induction
          (cdr pins) (ts-sampled-clock-step (car pins) model)
          (ts-settings-next-payload step pending)
          (ts-rng-configuration-after action seed)
          (ts-rng-generator-after action seed words))))))

(defthmd ts-sampled-command-replay-tracks-the-independent-receiver-and-parser
 (let ((end (ts-sampled-clock-final pins model))
       (replay (ts-sampled-command-replay (ts-sampled-clock-packets pins model)
                      (nth 0 model) (nth 1 model) pending seed words)))
   (and (equal (nth 0 replay) (nth 0 end)) (equal (nth 1 replay) (nth 1 end))))
 :hints (("Goal" :induct (ts-sampled-command-clock-induction pins model pending seed words)
    :in-theory (union-theories '((:induction ts-sampled-command-clock-induction) ts-sampled-clock-final
       ts-sampled-clock-packets ts-sampled-command-replay endp car-cons cdr-cons
       ts-sampled-clock-the-packet-row-and-step-use-the-input-pin-values
       ts-sampled-replay-nth-selects-only-constructed-lists (:e zp) (:e binary-+) (:e equal) (:e car) (:e cdr) (:e consp) (:e endp))
      (theory 'minimal-theory))
    :do-not '(preprocess))))

(defun ts-sampled-clock-holds-generator-p (pins model)
 (if (endp pins) t
    (and (equal (ts-sampled-clock-packet-kind (car pins) model) :hold)
         (ts-sampled-clock-holds-generator-p (cdr pins) (ts-sampled-clock-step (car pins) model)))))

(defthmd ts-sampled-clock-hold-edges-keep-the-reference-generator-words
 (implies (ts-sampled-clock-holds-generator-p pins model)
   (equal (nth 4 (ts-sampled-command-replay (ts-sampled-clock-packets pins model)
                                       (nth 0 model) (nth 1 model) pending seed words))
          words))
 :hints (("Goal" :induct (ts-sampled-command-clock-induction pins model pending seed words)
    :in-theory (union-theories '((:induction ts-sampled-command-clock-induction) ts-sampled-clock-holds-generator-p
       ts-sampled-clock-packets ts-sampled-command-replay ts-sampled-clock-packet-kind endp car-cons cdr-cons
       ts-sampled-clock-the-packet-row-and-step-use-the-input-pin-values
       ts-settings-action ts-rng-configuration-after ts-rng-generator-after ts-sampled-replay-nth-selects-only-constructed-lists
       (:e zp) (:e binary-+) (:e equal) (:e car) (:e cdr) (:e consp) (:e endp))
      (theory 'minimal-theory))
    :do-not '(preprocess))))

(defthmd ts-sampled-clock-final-and-packets-compose-over-adjacent-pin-histories
 (let ((middle (ts-sampled-clock-final first model)))
   (and (equal (ts-sampled-clock-final (append first rest) model)
               (ts-sampled-clock-final rest middle))
        (equal (ts-sampled-clock-packets (append first rest) model)
               (append (ts-sampled-clock-packets first model)
                       (ts-sampled-clock-packets rest middle)))))
 :hints (("Goal" :induct (ts-sampled-clock-final first model)
   :in-theory (union-theories '((:induction ts-sampled-clock-final)
       ts-sampled-clock-final ts-sampled-clock-packets binary-append endp car-cons cdr-cons
       (:e equal) (:e car) (:e cdr) (:e consp) (:e endp))
      (theory 'minimal-theory)) :do-not '(preprocess))))

(defthmd ts-sampled-clock-generator-replay-of-reference-packets
 (let* ((start (ts-sampled-clock-start))
        (packet-history (ts-sampled-clock-packets pins start))
        (end (ts-sampled-clock-final pins start)))
   (equal (ts-packet-generator-words (reverse (nth 6 end)))
          (nth 4 (ts-sampled-command-replay packet-history (nth 0 start) (nth 1 start) 0 '(1 0) '(1 0)))))
 :hints (("Goal" :use (
    ts-sampled-clock-from-start-records-exactly-the-reference-packets
    (:instance ts-sampled-command-replay-computes-the-same-generator-words
       (rows (ts-sampled-clock-packets pins (ts-sampled-clock-start)))
       (receiver (nth 0 (ts-sampled-clock-start))) (regs (nth 1 (ts-sampled-clock-start)))
       (pending 0) (seed '(1 0)) (words '(1 0))))
   :in-theory (union-theories '(ts-packet-generator-words ts-packet-seed-actions
       nth car-cons cdr-cons (:e zp) (:e binary-+) (:e ts-sampled-clock-start) (:e acl2::tp-rx-reset) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-generator-words-stay-fixed-through-a-held-suffix
 (let* ((start (ts-sampled-clock-start))
        (middle (ts-sampled-clock-final before start))
        (end (ts-sampled-clock-final (append before suffix) start)))
  (implies (ts-sampled-clock-holds-generator-p suffix middle)
    (equal (ts-packet-generator-words (reverse (nth 6 end)))
           (ts-packet-generator-words (reverse (nth 6 middle))))))
 :hints (("Goal" :use (
      (:instance ts-sampled-clock-generator-replay-of-reference-packets (pins before))
      (:instance ts-sampled-clock-generator-replay-of-reference-packets (pins (append before suffix)))
      (:instance ts-sampled-clock-final-and-packets-compose-over-adjacent-pin-histories
          (first before) (rest suffix) (model (ts-sampled-clock-start)))
      (:instance ts-sampled-command-replay-composes-over-adjacent-packet-histories
          (first (ts-sampled-clock-packets before (ts-sampled-clock-start)))
          (rest (ts-sampled-clock-packets suffix (ts-sampled-clock-final before (ts-sampled-clock-start))))
          (receiver (nth 0 (ts-sampled-clock-start))) (regs (nth 1 (ts-sampled-clock-start)))
          (pending 0) (seed '(1 0)) (words '(1 0)))
      (:instance ts-sampled-command-replay-tracks-the-independent-receiver-and-parser
          (pins before) (model (ts-sampled-clock-start)) (pending 0) (seed '(1 0)) (words '(1 0)))
      (:instance ts-sampled-clock-hold-edges-keep-the-reference-generator-words
          (pins suffix) (model (ts-sampled-clock-final before (ts-sampled-clock-start)))
          (pending (nth 2 (ts-sampled-command-replay (ts-sampled-clock-packets before (ts-sampled-clock-start))
                          (nth 0 (ts-sampled-clock-start)) (nth 1 (ts-sampled-clock-start)) 0 '(1 0) '(1 0))))
          (seed (nth 3 (ts-sampled-command-replay (ts-sampled-clock-packets before (ts-sampled-clock-start))
                          (nth 0 (ts-sampled-clock-start)) (nth 1 (ts-sampled-clock-start)) 0 '(1 0) '(1 0))))
          (words (nth 4 (ts-sampled-command-replay (ts-sampled-clock-packets before (ts-sampled-clock-start))
                          (nth 0 (ts-sampled-clock-start)) (nth 1 (ts-sampled-clock-start)) 0 '(1 0) '(1 0))))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-live-completion-selects-the-reference-token
 (implies (and (equal (nth 5 model) 1)
               (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
  (equal (nth 5 (ts-sampled-clock-interface pin model))
         (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) (nth 3 model)
                     (ts-packet-generator-words (reverse (nth 6 model)))))))
 :hints (("Goal" :use (ts-sampled-clock-packet-row-has-the-countdown-shape)
   :in-theory (union-theories '(ts-sampled-clock-interface ts-sampled-clock-packet-kind
       ts-service-model-core-row ts-sampled-nth-simplifies-only-on-a-constructed-list
       (:e zp) (:e nfix) (:e posp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-accepted-final-edge-supplies-the-reference-serial-payload
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit))
        (n (1- end))
        (pin (nth n pins))
        (out (ts-mp-state-at n pins start))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (ts-nc-live-window-p n pins start) (ts-qn-bits-p pin)
                (ts-link-agreement-p (cons pin rest) out (nth 0 model) (nth 1 model) (nth 2 model))
                (equal (nth 5 model) 1) (equal (nth 3 model) tape)
                (equal (ts-history-words-from-reset history reset)
                       (ts-packet-generator-words (reverse (nth 6 model)))))
   (ts-sampled-clock-current-controls-agree-p pin out model)))
 :hints (("Goal" :use (
    (:instance ts-service-the-accepted-selection-frontier-has-the-original-busy-phase-and-row (n 1023))
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
    ts-service-an-uncancelled-last-clock-produces-the-exact-sample-and-rng-successor
    (:instance ts-sampled-clock-a-completion-has-the-canonical-packet-shape
       (pin (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins))
       (prior (ts-mp-state-at (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins
                   (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
    (:instance ts-sampled-clock-matched-packet-shape-fixes-cancel-before-token
       (pin (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins))
       (prior (ts-mp-state-at (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins
                   (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
    (:instance ts-sampled-clock-a-live-completion-selects-the-reference-token
       (pin (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins)))
    (:instance ts-sampled-clock-a-selection-edge-refines-the-independent-service
       (pin (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins))
       (prior (ts-mp-state-at (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins
                   (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-env natp car-cons cdr-cons acl2::commutativity-of-+
       acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number
       (:e natp) (:e posp) (:e unsigned-byte-p) (:e equal) (:e binary-+) (:e member-equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
