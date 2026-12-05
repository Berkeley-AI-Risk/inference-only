; Fitted and independent ready-state transitions for the sampled service.

(in-package "SV")

(include-book "fitted-trained-service-session-invariant"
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

(local (defthmd ts-sampled-nth-simplifies-only-on-a-constructed-list
 (equal (nth n (cons x xs)) (if (zp n) x (nth (1- n) xs)))
 :hints (("Goal" :expand ((nth n (cons x xs))) :in-theory (enable nth)))))


(local (defthmd ts-sampled-zero-selection-is-car
 (equal (nth 0 x) (car x))
 :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd ts-sampled-clock-a-single-token-has-length-one
 (equal (len (list token)) 1)
 :hints (("Goal" :in-theory (enable len)))))

(defthmd ts-sampled-clock-canonical-controls-preserve-the-step-decision
 (equal (ts-launch-packet-p (ts-link-packet-row (ts-service-canonical-core-row core) tx) byte regs)
        (ts-launch-packet-p (ts-link-packet-row core tx) byte regs))
 :hints (("Goal" :in-theory (union-theories '(ts-launch-packet-p ts-link-packet-row
      ts-service-canonical-core-row ts-service-model-core-row ts-service-core-idle-p ts-service-core-completion-p
      ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-qualified-launch-test-is-the-reference-step-decision
 (let* ((pin (car pins))
        (env (ts-qn-env pin prior))
        (ref (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model)))
        (raw (ts-packet-control-row (car pin) (cadr pin) env))
        (byte (nth 6 (nth 0 model))) (regs (nth 1 model)))
   (implies (and (ts-sampled-clock-current-controls-agree-p pin prior model)
                 (ts-link-agreement-p pins prior (nth 0 model) regs (nth 2 model)))
     (equal (ts-launch-packet-p raw byte regs) (ts-launch-packet-p ref byte regs))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-canonical-controls-preserve-the-step-decision
       (core (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior)))
       (byte (nth 6 (nth 0 model))) (regs (nth 1 model)) (tx (nth 2 model)))
    (:instance ts-link-three-core-controls-and-transmitter-supply-the-command-row
       (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
   :in-theory (union-theories '(ts-qn-env ts-sampled-clock-current-controls-agree-p ts-link-agreement-p ts-link-core-row
      ts-sampled-nth-simplifies-only-on-a-constructed-list (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-reference-launch-predicate-covers-every-accepted-step
 (equal (ts-sampled-clock-launches-p pin model)
        (ts-launch-packet-p (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model))
              (nth 6 (nth 0 model)) (nth 1 model)))
 :hints (("Goal" :use (ts-sampled-clock-packet-row-has-the-countdown-shape)
   :in-theory (union-theories '(ts-sampled-clock-launches-p ts-launch-packet-p ts-link-packet-row ts-service-model-core-row
        ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons cons-equal posp zp nfix
        (:e zp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-matched-nonlaunching-edge-keeps-the-idle-core-ready
 (let* ((pin (car pins)) (env (ts-qn-env pin prior))
        (out (ts-row-state-after prior pin)) (after (ts-qn-env (cadr pins) out)))
  (implies (and (consp pins)
                (ts-sampled-clock-current-controls-agree-p pin prior model)
                (ts-launch-agreement pins prior (nth 0 model) (nth 1 model) (nth 2 model) (nth 4 model))
                (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
                (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
                (ts-sampled-clock-arithmetic-ready-p prior)
                (not (ts-sampled-clock-launches-p pin model)))
   (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
        (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) after))
        (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) after))
        (ts-sampled-clock-arithmetic-ready-p out))))
 :hints (("Goal" :use (
    ts-sampled-clock-the-qualified-launch-test-is-the-reference-step-decision
    (:instance ts-sampled-clock-the-reference-launch-predicate-covers-every-accepted-step (pin (car pins)))
    (:instance ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
      (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)))
    (:instance ts-launch-idle-core-busy-bit-is-exactly-the-software-step-decision
      (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
    (:instance ts-sampled-clock-passive-cursor-is-typed-on-the-next-edge
      (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
    (:instance ts-sampled-clock-a-matched-edge-has-the-independent-cancel-decision)
    (:instance ts-sampled-clock-both-engine-readiness-flags-read-only-registered-state (pin (list (caar pins) (cadar pins))))
    (:instance ts-runidle-a-typed-idle-clock-carries-all-readiness-into-the-next-edge (rst (caar pins)) (rx (cadar pins)) (pins nil))
    (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
   :in-theory (union-theories '(ts-qn-env ts-sampled-clock-current-controls-agree-p
      ts-launch-agreement ts-link-agreement-p ts-launch-idle-fault-free-p ts-launch-observe ts-head-clock-field ts-control-core-busy-form
      ts-runidle-defined-idle-cursor-p ts-sampled-clock-arithmetic-ready-p
      (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-step-packet-starts-without-changing-the-tape
 (implies (and (ts-launch-packet-p packet byte regs) (natp (nth 5 regs)))
    (and (< 0 (nth 5 regs)) (<= (nth 5 regs) 128)
         (equal (car (ts-packet-command-step packet byte regs)) :hold)
         (equal (ts-link-packet-reply packet byte regs) '(0 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-launch-packet-p ts-packet-command-step ts-uart-command-step
         ts-link-packet-reply ts-link-reply-pair ts-parser-edge-spec natp
         ts-sampled-zero-selection-is-car ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
         (:e member-equal) (:e loghead) (:e logand) (:e ash) (:e zp) (:e binary-+) (:e equal) (:e <))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-launch-keeps-both-tape-and-cache-and-loads-the-deadline
 (let ((next (ts-sampled-clock-step pin model)) (cached (nth 4 model))
       (tape (nth 3 model)) (regs (nth 1 model)))
  (implies (and (ts-sampled-clock-tape-geometry-p model)
                (equal (nth 5 model) 0) (ts-sampled-clock-launches-p pin model))
   (and (equal (nth 3 next) tape) (equal (nth 4 next) cached)
        (equal (nth 5 next) (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
        (posp (nth 5 next)) (posp (len tape)) (<= (len tape) 128))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-the-reference-launch-predicate-covers-every-accepted-step)
    (:instance ts-sampled-clock-the-step-packet-starts-without-changing-the-tape
         (packet (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model)))
         (regs (nth 1 model)) (byte (nth 6 (nth 0 model))))
    (:instance ts-sampled-clock-a-model-launch-loads-the-fitted-request-length)
    (:instance ts-lpos-the-request-clock-is-positive (cached (nth 4 model)) (limit (ts-lpos-request-limit (nth 1 model))))
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw
        (cached (nth 4 model)) (limit (ts-lpos-request-limit (nth 1 model)))))
   :in-theory (union-theories '(ts-sampled-clock-tape-geometry-p ts-sampled-clock-step ts-sampled-clock-packet-kind
       ts-sampled-clock-launches-p ts-lpos-request-limit ts-sampled-nth-simplifies-only-on-a-constructed-list
       natp posp zp unsigned-byte-p integer-range-p acl2::loghead-identity
       car-cons cdr-cons (:type-prescription len) (:e bitp) (:e nfix) (:e natp) (:e expt)
       (:e member-equal) (:e zp) (:e binary-+) (:e integerp) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-matched-edge-writes-only-for-reference-append-or-commit
 (let* ((pin (car pins))
        (env (ts-qn-env pin prior))
        (ref (ts-sampled-clock-interface pin model))
        (reply (ts-link-packet-reply (ts-link-packet-row ref (nth 2 model))
                                  (nth 6 (nth 0 model)) (nth 1 model))))
  (implies (and (consp pins) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
   (equal (svex-eval (ts-lpos-tape-write-contact) env)
          (if (or (equal reply '(1 #x80)) (equal reply '(1 #x81))) 1 0))))
 :hints (("Goal" :use (
    (:instance ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
       (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)))
    (:instance ts-tape-the-independent-decoder-selects-each-fitted-tape-write (rst (caar pins)) (rx (cadar pins)))
    (:instance ts-service-the-reply-pair-uses-the-canonical-core-row
       (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior)))
       (byte (nth 6 (nth 0 model))) (regs (nth 1 model)) (tx (nth 2 model)))
    (:instance ts-link-three-core-controls-and-transmitter-supply-the-command-row
       (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
   :in-theory (union-theories '(ts-qn-env ts-link-agreement-p ts-sampled-clock-current-controls-agree-p
       ts-link-packet-reply ts-link-reply-pair cons-equal car-cons cdr-cons member-equal
       ts-sampled-nth-simplifies-only-on-a-constructed-list (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-noncancelled-idle-step-retains-the-reference-cache-and-expected-tape
 (let* ((tape (nth 3 model)) (cached (nth 4 model))
        (row (ts-sampled-clock-interface pin model))
        (packet (ts-link-packet-row row (nth 2 model)))
        (reply (ts-link-packet-reply packet (nth 6 (nth 0 model)) (nth 1 model)))
        (after (ts-sampled-clock-step pin model)))
  (implies (and (equal (nth 5 model) 0)
                (ts-service-binary-parser-inputs-p row (nth 6 (nth 0 model)) (nth 1 model) (nth 2 model))
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
    (and (not (equal reply '(1 #x81)))
         (equal (nth 4 after) cached)
         (equal (nth 3 after)
                (if (equal reply '(1 #x80))
                    (append tape (list (ts-service-token-from-append-registers (nth 1 model))))
                    tape)))))
 :hints (("Goal" :use (
     (:instance ts-sampled-clock-visible-token-replies-use-the-fitting-completion-marker)
     (:instance ts-sampled-parser-the-length-and-reply-match-the-reference-tape-action
        (row (ts-sampled-clock-interface pin model))
        (byte (nth 6 (nth 0 model))) (regs (nth 1 model)) (transmitter (nth 2 model))))
   :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-packet-kind
       ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons cons-equal
       (:e zp) (:e binary-+) (:e equal) (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-idle-noncancelled-edge-maintains-the-fitted-tape
 (let* ((pin (car pins))
        (env (ts-qn-env pin prior))
        (after (ts-row-state-after prior pin))
        (next (ts-sampled-clock-step pin model)))
  (implies (and (consp pins) (ts-qn-bits-p pin) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model))
                (equal (nth 5 model) 0) (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (ts-sampled-clock-tape-geometry-p model) (ts-sampled-fitted-tape-agrees-p prior model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
    (ts-sampled-fitted-tape-agrees-p after next)))
 :hints (("Goal" :use (
    ts-sampled-clock-a-matched-edge-writes-only-for-reference-append-or-commit
    (:instance ts-sampled-clock-the-reference-interface-has-the-parser-types (pin (car pins)) (rest (cdr pins)))
    (:instance ts-sampled-clock-a-noncancelled-idle-step-retains-the-reference-cache-and-expected-tape (pin (car pins)))
    (:instance ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
       (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)))
    (:instance ts-service-an-idle-append-preserves-the-fitted-tape-and-cache-prefix
       (rst (caar pins)) (rx (cadar pins)) (tape (nth 3 model)) (cached (nth 4 model)))
    (:instance ts-service-a-passive-no-write-clock-keeps-the-tape-and-model-cache
       (rst (caar pins)) (rx (cadar pins)) (tape (nth 3 model)) (cached (nth 4 model)))
    (:instance ts-service-the-reply-pair-uses-the-canonical-core-row
       (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior)))
       (byte (nth 6 (nth 0 model))) (regs (nth 1 model)) (tx (nth 2 model)))
    (:instance ts-link-three-core-controls-and-transmitter-supply-the-command-row
       (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length"))
       (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (:instance ts-launch-tape-length-is-the-independent-parsers-sixth-register
       (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
    (:instance ts-sampled-clock-a-single-token-has-length-one
       (token (ts-service-token-from-append-registers (nth 1 model)))))
   :in-theory (union-theories '(ts-qn-env ts-sampled-clock-current-controls-agree-p ts-link-agreement-p
       ts-sampled-clock-tape-geometry-p ts-sampled-fitted-tape-agrees-p ts-launch-word ts-qn-bits-p
       car-cons cdr-cons cons-equal natp zp unsigned-byte-p integer-range-p (:type-prescription len)
       acl2::len-of-append acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
       (:e expt) (:e integerp) (:e natp) (:e equal) (:e <) (:e binary-+) (:e member-equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-cancelled-matched-edge-establishes-an-empty-ready-session
 (let* ((pin (car pins))
        (env (ts-qn-env pin prior))
        (next (ts-sampled-clock-step pin model)))
  (implies (and (consp pins) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model))
                (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))
                (ts-runidle-lut-word-types-p env))
   (and (equal (nth 5 next) 0)
        (ts-sampled-session-ready-p (cadr pins) (ts-row-state-after prior pin) next))))
 :hints (("Goal" :use (
    ts-sampled-clock-a-matched-edge-has-the-independent-cancel-decision
    (:instance ts-sampled-clock-a-reset-or-clear-empties-the-reference-request-and-tape (pin (car pins)))
    (:instance ts-service-a-cancel-clock-restores-the-idle-controls-and-arithmetic-readiness
       (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)) (pins nil))
    (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
    (:instance ts-service-an-empty-cache-prefix-does-not-depend-on-fitted-memory
       (prior (ts-row-state-after prior (car pins))) (ram (ts-lpos-model-prefix 0 0 nil nil)) (tape nil))
    (:instance ts-tape-the-empty-tape-needs-no-fitted-memory-initialization
       (prior (ts-row-state-after prior (car pins)))))
   :in-theory (union-theories '(ts-qn-env ts-sampled-clock-current-controls-agree-p ts-sampled-session-ready-p
       ts-sampled-fitted-tape-agrees-p ts-sampled-clock-arithmetic-ready-p ts-launch-observe ts-head-clock-field
       ts-control-core-busy-form (:e member-equal) (:e len) (:e binary-+) (:e unsigned-byte-p) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-session-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))

(local (defthmd ts-sampled-clock-the-unread-request-tail-advances-by-one
 (implies (natp n) (equal (nthcdr (1+ n) pins) (cdr (nthcdr n pins))))
 :hints (("Goal" :use ((:instance acl2::nthcdr-of-cdr (i n) (x pins)))
     :expand ((nthcdr (1+ n) pins)) :in-theory (e/d (natp zp) (nthcdr))))))

(defthmd ts-sampled-clock-an-ordinary-active-edge-keeps-its-live-request-witness
 (let* ((pin (car pins))
        (next (ts-sampled-clock-step pin model))
        (after (ts-row-state-after prior pin))
        (extended (append prefix (list pin)))
        (new-origin (ts-sampled-request-more-elapsed origin)))
  (implies (and (consp pins) (ts-qn-bits-p pin) (ts-sampled-session-invariant pins prior model prefix origin reset)
                (< 1 (nth 5 model)) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
    (and (posp (nth 5 next))
         (equal (ts-sampled-session-next-origin pins model prefix origin) new-origin)
         (ts-sampled-request-live-agreement new-origin (cdr pins) after next extended reset))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-an-uninterrupted-matched-edge-extends-the-live-request
       (n (nth 4 origin)) (pins (nth 2 origin)) (rest (cdr pins))
       (prior (ts-lpos-launched-state (car (nth 1 origin)) (cadr (nth 1 origin)) (ts-row-replay (nth 0 origin) reset))))
    (:instance ts-sampled-clock-an-ordinary-running-edge-holds-the-generator (pin (car pins)))
    (:instance ts-sampled-clock-ordinary-running-edges-preserve-tape-and-cache (pin (car pins)))
    (:instance ts-sampled-clock-the-reference-interface-has-the-parser-types (pin (car pins)) (rest (cdr pins)))
    (:instance ts-sampled-clock-extending-a-matched-prefix-keeps-the-original-replays (pin (car pins)))
    (:instance ts-sampled-clock-a-reference-hold-clock-extends-a-held-prefix
       (prefix (ts-fb-ticks (nth 4 origin) 0 (nth 2 origin))) (pin (car pins))
       (model (ts-sampled-clock-final (append (nth 0 origin) (list (nth 1 origin))) (ts-sampled-clock-start))))
    (:instance ts-sampled-clock-final-and-packets-compose-over-adjacent-pin-histories
       (first (append (nth 0 origin) (list (nth 1 origin))))
       (rest (ts-fb-ticks (nth 4 origin) 0 (nth 2 origin))) (model (ts-sampled-clock-start)))
    (:instance ts-sampled-clock-a-following-indexed-request-clock-extends-the-same-list
       (n (nth 4 origin)) (pins (nth 2 origin)))
    (:instance ts-sampled-clock-a-following-physical-state-is-the-next-index
       (n (nth 4 origin)) (pins (nth 2 origin))
       (prior (ts-lpos-launched-state (car (nth 1 origin)) (cadr (nth 1 origin)) (ts-row-replay (nth 0 origin) reset)))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement
      ts-sampled-session-next-origin ts-sampled-request-more-elapsed ts-sampled-clock-launches-p
      ts-launch-agreement ts-link-agreement-p ts-sampled-nth-simplifies-only-on-a-constructed-list
      ts-sampled-clock-the-unread-request-tail-advances-by-one ts-sampled-clock-session-append-associative
      acl2::car-of-nthcdr car-cons cdr-cons cons-equal binary-append posp natp nfix zp
      acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
      acl2::unicity-of-0 fix-of-number acl2::distributivity-of-minus-over-+
      (:e zp) (:e natp) (:e integerp) (:e <) (:e equal) (:e member-equal) (:e binary-+))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-ordinary-active-edge-maintains-passive-tail-readiness
 (let* ((pin (car pins))
        (next (ts-sampled-clock-step pin model))
        (after (ts-row-state-after prior pin))
        (new-origin (ts-sampled-request-more-elapsed origin)))
  (implies (and (consp pins) (ts-qn-bits-p pin) (ts-sampled-session-reachable-p pins prior model prefix origin reset)
                (< 1 (nth 5 model)) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
    (ts-sampled-session-tail-ready-p (cdr pins) after next new-origin)))
 :hints (("Goal" :cases ((<= (+ 262144 (ts-lpos-request-before-scoring-clock (nth 4 (nth 3 origin))
                                     (ts-lpos-request-limit (nth 1 (nth 3 origin))))) (nth 4 origin)))
   :use (
    (:instance ts-sampled-clock-an-uninterrupted-matched-edge-extends-the-live-request
       (n (nth 4 origin)) (pins (nth 2 origin)) (rest (cdr pins))
       (prior (ts-lpos-launched-state (car (nth 1 origin)) (cadr (nth 1 origin)) (ts-row-replay (nth 0 origin) reset))))
    (:instance ts-sampled-clock-the-accepted-head-exits-with-a-typed-ready-core
       (pins (nth 2 origin)) (q (cadr pins))
       (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin))) (prior (ts-row-replay (nth 0 origin) reset))
       (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
       (cached (nth 4 (nth 3 origin))) (tape (nth 3 (nth 3 origin))))
    (:instance ts-sampled-clock-a-following-physical-state-is-the-next-index
       (n (nth 4 origin)) (pins (nth 2 origin))
       (prior (ts-lpos-launched-state (car (nth 1 origin)) (cadr (nth 1 origin)) (ts-row-replay (nth 0 origin) reset))))
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
       (pins (nth 2 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin))) (prior (ts-row-replay (nth 0 origin) reset))
       (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
       (cached (nth 4 (nth 3 origin))) (tape (nth 3 (nth 3 origin))))
    (:instance ts-service-the-accepted-clock-cuts-are-natural
       (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin)))))
    ts-sampled-clock-a-matched-nonlaunching-edge-keeps-the-idle-core-ready)
   :in-theory (union-theories '(ts-sampled-session-reachable-p ts-sampled-session-invariant ts-sampled-request-live-agreement
      ts-sampled-session-tail-ready-p ts-sampled-passive-core-ready-p ts-sampled-request-more-elapsed
      ts-sampled-clock-launches-p ts-launch-agreement ts-link-agreement-p ts-sampled-nth-simplifies-only-on-a-constructed-list
      acl2::car-of-nthcdr car-cons cdr-cons cons-equal posp natp nfix zp
      acl2::fold-consts-in-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
      acl2::unicity-of-0 fix-of-number (:e zp) (:e natp) (:e integerp) (:e <) (:e equal) (:e member-equal) (:e binary-+))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-idle-packet-launches-the-proved-request
 (let* ((pin (car pins))
        (receiver (nth 0 model)) (regs (nth 1 model)) (tx (nth 2 model))
        (tape (nth 3 model)) (cached (nth 4 model)))
  (implies (and (consp pins) (ts-qn-bits-p pin)
                (equal (nth 5 model) 0) (ts-sampled-clock-launches-p pin model)
                (ts-sampled-session-ready-p pin prior model)
                (ts-launch-agreement pins prior receiver regs tx cached)
                (ts-sampled-clock-tape-geometry-p model)
                (ts-sampled-clock-current-controls-agree-p pin prior model))
    (ts-lpos-request-entry-p (car pin) (cadr pin) prior receiver regs tx cached (cdr pins) tape)))
 :hints (("Goal" :use (
      ts-sampled-an-idle-model-launch-is-the-accepted-fitted-step
      (:instance ts-sampled-clock-a-launch-keeps-both-tape-and-cache-and-loads-the-deadline (pin (car pins)))
      (:instance ts-sampled-clock-both-engine-readiness-flags-read-only-registered-state
         (pin (list (caar pins) (cadar pins))))
      (:instance ts-sampled-clock-a-matched-edge-has-the-independent-cancel-decision)
      (:instance ts-service-an-accepted-step-from-a-ready-idle-core-establishes-the-request-entry
         (rst (caar pins)) (rx (cadar pins)) (pins (cdr pins))
         (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)) (tape (nth 3 model)) (cached (nth 4 model))))
   :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-sampled-session-ready-p ts-sampled-clock-arithmetic-ready-p
      ts-launch-agreement ts-launch-idle-fault-free-p ts-launch-observe ts-head-clock-field ts-control-core-busy-form
      ts-sampled-clock-tape-geometry-p ts-sampled-fitted-tape-agrees-p ts-runidle-defined-idle-cursor-p
      posp zp car-cons cdr-cons (:e zp) (:e unsigned-byte-p) (:e equal) (:e integerp) (:e <))
     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-launch-creates-the-live-request-witness
 (let* ((pin (car pins))
        (next (ts-sampled-clock-step pin model)) (after (ts-row-state-after prior pin))
        (extended (append prefix (list pin))) (new-origin (ts-sampled-session-next-origin pins model prefix origin)))
  (implies (and (consp pins) (ts-qn-bits-p pin) (equal pin (list (car pin) (cadr pin)))
                (ts-sampled-session-reachable-p pins prior model prefix origin reset)
                (equal (nth 5 model) 0) (ts-sampled-clock-launches-p pin model)
                (ts-sampled-clock-current-controls-agree-p pin prior model))
    (and (posp (nth 5 next))
         (ts-sampled-request-live-agreement new-origin (cdr pins) after next extended reset)
         (ts-sampled-session-tail-ready-p (cdr pins) after next new-origin))))
 :hints (("Goal" :use (
      ts-sampled-clock-an-idle-packet-launches-the-proved-request
      (:instance ts-sampled-clock-a-launch-keeps-both-tape-and-cache-and-loads-the-deadline (pin (car pins)))
      (:instance ts-sampled-clock-extending-a-matched-prefix-keeps-the-original-replays (pin (car pins)))
      (:instance ts-sampled-clock-matched-controls-establish-fitted-serial-qualification
        (pins prefix) (prior reset) (model (ts-sampled-clock-start)))
      (:instance ts-issue-the-request-entry-has-legal-start-and-limit
        (rst (caar pins)) (rx (cadar pins)) (pins (cdr pins))
        (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)) (tape (nth 3 model)) (cached (nth 4 model)))
      (:instance ts-service-the-accepted-clock-cuts-are-natural
        (cached (nth 4 model)) (limit (ts-lpos-request-limit (nth 1 model)))))
   :expand ((:free (pins) (ts-fb-ticks 0 0 pins))
            (:free (prior pins) (ts-nc-live-window-p 0 pins prior))
            (:free (prior pins) (ts-mp-state-at 0 pins prior))
            (:free (model) (ts-sampled-clock-holds-generator-p nil model)))
   :in-theory (union-theories '(ts-sampled-session-reachable-p ts-sampled-session-invariant
      ts-sampled-request-live-agreement ts-sampled-session-tail-ready-p ts-sampled-session-next-origin ts-sampled-request-origin
      ts-sampled-session-ready-p ts-sampled-fitted-tape-agrees-p ts-lpos-launched-state
      ts-sampled-nth-simplifies-only-on-a-constructed-list acl2::append-to-nil acl2::true-listp-of-append
      endp posp natp nfix zp nthcdr car-cons cdr-cons
      (:e nthcdr) (:e true-listp) (:e consp) (:e endp) (:e zp) (:e binary-+) (:e equal) (:e <))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-next-count-is-a-natural-number
 (let ((next (ts-sampled-clock-step pin model)))
  (implies (and (natp (nth 5 model)) (ts-sampled-clock-tape-geometry-p model))
    (natp (nth 5 next))))
 :hints (("Goal" :cases ((posp (nth 5 model)) (ts-sampled-clock-launches-p pin model)
                         (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear)))
   :use (
      ts-sampled-clock-one-more-active-edge-consumes-one-request-clock
      ts-sampled-clock-a-reset-or-clear-empties-the-reference-request-and-tape
      ts-sampled-clock-a-waiting-reference-clock-maintains-zero-request-clocks
      ts-sampled-clock-a-launch-keeps-both-tape-and-cache-and-loads-the-deadline)
   :in-theory (union-theories '(natp posp zp (:e integerp) (:e natp) (:e binary-+) (:e equal) (:e <))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-common-session-conditions-survive-a-matched-edge
 (let* ((pin (car pins))
        (next (ts-sampled-clock-step pin model))
        (after (ts-row-state-after prior pin))
        (extended (append prefix (list pin))))
  (implies (and (consp pins) (ts-qn-bits-p pin)
                (ts-sampled-session-invariant pins prior model prefix origin reset)
                (ts-sampled-clock-current-controls-agree-p pin prior model))
    (and (equal after (ts-row-replay extended reset))
         (equal next (ts-sampled-clock-final extended (ts-sampled-clock-start)))
         (ts-sampled-clock-controls-agree-p extended reset (ts-sampled-clock-start))
         (ts-launch-agreement (cdr pins) after (nth 0 next) (nth 1 next) (nth 2 next) (nth 4 next))
         (ts-sampled-clock-tape-geometry-p next) (natp (nth 5 next)))))
 :hints (("Goal" :use (
      (:instance ts-sampled-clock-extending-a-matched-prefix-keeps-the-original-replays (pin (car pins)))
      ts-sampled-clock-a-matched-edge-maintains-launch-agreement
      (:instance ts-sampled-clock-the-independent-tape-length-and-cache-remain-bounded (pin (car pins)))
      (:instance ts-sampled-clock-the-next-count-is-a-natural-number (pin (car pins)))
      (:instance ts-sampled-clock-the-reference-interface-has-the-parser-types (pin (car pins)) (rest (cdr pins))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-clock-tape-geometry-p
        ts-launch-agreement ts-link-agreement-p car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-uncancelled-completion-appends-the-selected-token
 (let* ((tape (nth 3 model))
        (after (ts-sampled-clock-step pin model)))
  (implies (and (equal (nth 5 model) 1)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
   (and (equal (nth 3 after)
          (append tape (list (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape
                                    (ts-packet-generator-words (reverse (nth 6 model))))))))
        (equal (nth 4 after) (loghead 7 (len tape)))
        (equal (nth 5 after) 0))))
 :hints (("Goal" :use (ts-sampled-clock-a-reference-completion-is-cancel-or-commit
                        ts-sampled-clock-a-live-completion-selects-the-reference-token)
    :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-packet-kind member-equal
         ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons cdr-cons
         (:e member-equal) (:e nfix) (:e posp) (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-qualified-final-edge-returns-idle-with-the-reference-tape
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit))
        (draw-history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (pin (nth (1- end) pins))
        (out (ts-mp-state-at end pins start))
        (next (ts-sampled-clock-step pin model)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape)
                (ts-nc-live-window-p end pins start)
                (equal (nth 5 model) 1) (equal (nth 3 model) tape)
                (equal (ts-history-words-from-reset draw-history reset)
                       (ts-packet-generator-words (reverse (nth 6 model))))
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
   (and (equal (nth 5 next) 0)
        (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at end pins start)) 0)
        (ts-sampled-fitted-tape-agrees-p out next))))
 :hints (("Goal" :use (
    ts-tape-the-accepted-commit-records-the-new-length-and-executable-cache-prefix
    (:instance ts-service-the-reached-scoring-boundary-has-the-pre-scoring-control-history
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
        (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
    (:instance ts-service-the-accepted-selection-frontier-has-the-original-busy-phase-and-row (n 1024))
    (:instance ts-sampled-clock-an-uncancelled-completion-appends-the-selected-token
       (pin (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins))))
   :in-theory (union-theories '(ts-sampled-fitted-tape-agrees-p ts-service-core-idle-p
      acl2::commutativity-of-+ acl2::fold-consts-in-+ fix-of-number natp
      (:e natp) (:e equal) (:e integerp) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
