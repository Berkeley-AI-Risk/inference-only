; The authenticated sampled fit03 netlist refines the fixed temperature-one

; service on every finite binary serial and reset history from configured startup.

(in-package "SV")

(include-book "fitted-trained-service-session-transitions"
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

(local (defthmd ts-sampled-clock-the-draw-history-has-the-reset-reference-uart
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (ref (ts-sampled-clock-start))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit raw)))
  (implies (and (bitp first-rx) (bitp rst) (bitp rx)
                (ts-link-core-history-p serial-prefix reset))
    (ts-link-agreement-p history reset (nth 0 ref) (nth 1 ref) (nth 2 ref))))
 :hints (("Goal" :cases ((consp serial-prefix))
   :use ((:instance ts-link-reset-establishes-joint-receiver-parser-and-transmitter-agreement
             (prior powerup) (pins (ts-lpos-request-serial-history serial-prefix rst rx cached limit raw))))
   :expand ((ts-link-core-history-p serial-prefix (ts-row-state-after powerup (list 0 first-rx))))
   :in-theory (union-theories '(ts-lpos-request-serial-history binary-append endp nth car-cons cdr-cons
        (:e ts-sampled-clock-start) (:e acl2::tp-rx-reset) (:e zp) (:e binary-+) (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-sampled-clock-the-unread-request-tail-advances-by-one
 (implies (natp n) (equal (nthcdr (1+ n) pins) (cdr (nthcdr n pins))))
 :hints (("Goal" :use ((:instance acl2::nthcdr-of-cdr (i n) (x pins)))
     :expand ((nthcdr (1+ n) pins)) :in-theory (e/d (natp zp) (nthcdr))))))

(defun ts-sampled-request-inference-start (origin reset)
 (let ((launch (nth 1 origin)))
   (ts-lpos-launched-state (car launch) (cadr launch) (ts-row-replay (nth 0 origin) reset))))

(defun ts-sampled-request-deadline (origin)
 (let ((initial (nth 3 origin)))
   (ts-lpos-request-commit-clock (nth 4 initial) (ts-lpos-request-limit (nth 1 initial)))))

(defun ts-sampled-request-draw (origin)
 (let ((initial (nth 3 origin)))
   (ts-lpos-request-draw-clock (nth 4 initial) (ts-lpos-request-limit (nth 1 initial)))))

(defun ts-sampled-request-draw-history (origin)
 (let ((launch (nth 1 origin)) (initial (nth 3 origin)))
   (ts-lpos-request-serial-history (nth 0 origin) (car launch) (cadr launch)
         (nth 4 initial) (ts-lpos-request-limit (nth 1 initial)) (nth 2 origin))))

(defthmd ts-sampled-clock-a-last-request-clock-falls-after-the-draw-and-head
 (let* ((initial (nth 3 origin))
        (head (+ 262144 (ts-lpos-request-before-scoring-clock (nth 4 initial)
                                    (ts-lpos-request-limit (nth 1 initial))))))
  (implies (and (posp (nth 5 model))
               (ts-sampled-session-invariant pins prior model prefix origin reset)
               (equal (nth 5 model) 1))
    (and (equal (nth 4 origin) (1- (ts-sampled-request-deadline origin)))
         (<= 0 (ts-sampled-request-draw origin))
         (integerp (ts-sampled-request-draw origin))
         (<= (ts-sampled-request-draw origin) (nth 4 origin))
         (<= head (nth 4 origin)))))
 :hints (("Goal" :use (
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw
         (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin)))))
    (:instance ts-service-the-accepted-clock-cuts-are-natural
         (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin)))))
    (:instance ts-issue-the-request-entry-has-legal-start-and-limit
       (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin))) (pins (nth 2 origin))
       (prior (ts-row-replay (nth 0 origin) reset))
       (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
       (tape (nth 3 (nth 3 origin))) (cached (nth 4 (nth 3 origin)))))
   :in-theory (union-theories '(ts-sampled-request-deadline ts-sampled-request-draw
       ts-sampled-session-invariant ts-sampled-request-live-agreement natp posp zp
       acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
       acl2::inverse-of-+ acl2::distributivity-of-minus-over-+ fix-of-number acl2::unicity-of-0
       (:e integerp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-at-the-last-edge-the-words-are-those-of-the-fitted-draw
 (let ((reset (ts-row-state-after powerup (list 0 first-rx))))
  (implies (and (bitp first-rx) (ts-sampled-session-invariant pins prior model prefix origin reset)
                (equal (nth 5 model) 1))
    (equal (ts-history-words-from-reset (ts-sampled-request-draw-history origin) reset)
           (ts-packet-generator-words (reverse (nth 6 model))))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-a-last-request-clock-falls-after-the-draw-and-head
             (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-the-draw-history-has-the-reset-reference-uart
         (serial-prefix (nth 0 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin)))
         (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin)))) (raw (nth 2 origin)))
    (:instance ts-sampled-clock-the-accepted-draw-words-match-the-held-reference-history
       (serial-prefix (nth 0 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin)))
       (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin))))
       (pins (nth 2 origin)) (n (nth 4 origin))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement
        ts-sampled-request-draw ts-sampled-request-draw-history ts-qn-bits-p natp posp zp (:e posp) (:e zp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-live-session-state-observes-the-original-request-clock
 (let* ((pin (car pins)) (raw (nth 2 origin)) (n (nth 4 origin))
        (start (ts-sampled-request-inference-start origin reset)))
  (implies (and (consp pins) (ts-sampled-session-invariant pins prior model prefix origin reset)
                (posp (nth 5 model)))
    (and (equal (ts-mp-state-at n raw start) prior) (equal pin (nth n raw))
         (equal (cdr pins) (nthcdr (1+ n) raw))
         (equal (ts-row-state-after prior pin) (ts-mp-state-at (1+ n) raw start)))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-the-unread-request-tail-advances-by-one (n (nth 4 origin)) (pins (nth 2 origin)))
    (:instance ts-sampled-clock-a-following-physical-state-is-the-next-index
         (n (nth 4 origin)) (pins (nth 2 origin)) (prior (ts-sampled-request-inference-start origin reset))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement ts-sampled-request-inference-start
       acl2::car-of-nthcdr posp natp zp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-next-index-of-a-last-edge-is-its-deadline
 (implies (and (ts-sampled-session-invariant pins prior model prefix origin reset)
               (equal (nth 5 model) 1))
          (equal (1+ (nth 4 origin)) (ts-sampled-request-deadline origin)))
 :hints (("Goal" :use (ts-sampled-clock-a-last-request-clock-falls-after-the-draw-and-head)
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement
       ts-sampled-request-deadline acl2::fold-consts-in-+ acl2::commutativity-of-+
       acl2::associativity-of-+ acl2::inverse-of-+ posp natp zp fix-of-number acl2::unicity-of-0
       (:e posp) (:e zp) (:e integerp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-live-commit-reaches-its-request-deadline
 (let ((reset (ts-row-state-after powerup (list 0 first-rx))) (pin (car pins)))
  (implies (and (consp pins)
                (ts-sampled-session-invariant pins prior model prefix origin reset)
                (equal (nth 5 model) 1)
                (ts-sampled-clock-current-controls-agree-p pin prior model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
   (ts-nc-live-window-p (ts-sampled-request-deadline origin) (nth 2 origin)
                           (ts-sampled-request-inference-start origin reset))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-the-live-session-state-observes-the-original-request-clock
           (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-the-next-index-of-a-last-edge-is-its-deadline
             (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-a-last-request-clock-falls-after-the-draw-and-head
             (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-an-uninterrupted-matched-edge-extends-the-live-request
       (n (nth 4 origin)) (pins (nth 2 origin)) (rest (cdr pins))
       (prior (ts-sampled-request-inference-start origin (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement
      ts-sampled-request-inference-start ts-sampled-request-deadline ts-launch-agreement ts-link-agreement-p
      acl2::cons-car-cdr acl2::car-of-nthcdr car-cons cdr-cons posp zp
      acl2::fold-consts-in-+ acl2::commutativity-of-+ fix-of-number acl2::unicity-of-0 acl2::distributivity-of-minus-over-+ acl2::inverse-of-+
      (:e posp) (:e zp) (:e equal) (:e member-equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-last-live-clock-establishes-the-ready-tape-and-idle-phase
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (pin (car pins))
        (after (ts-row-state-after prior pin))
        (next (ts-sampled-clock-step pin model)))
  (implies (and (consp pins) (bitp first-rx)
                (ts-sampled-session-invariant pins prior model prefix origin reset)
                (equal (nth 5 model) 1)
                (ts-sampled-clock-current-controls-agree-p pin prior model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
    (and (equal (nth 5 next) 0)
         (equal (svex-eval (ts-control-phase-form) (ts-qn-env (cadr pins) after)) 0)
         (ts-sampled-fitted-tape-agrees-p after next))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-the-live-session-state-observes-the-original-request-clock
           (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-the-next-index-of-a-last-edge-is-its-deadline
             (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-a-last-request-clock-falls-after-the-draw-and-head
             (reset (ts-row-state-after powerup (list 0 first-rx))))
    ts-sampled-clock-at-the-last-edge-the-words-are-those-of-the-fitted-draw
    ts-sampled-clock-a-live-commit-reaches-its-request-deadline
    (:instance ts-sampled-clock-the-qualified-final-edge-returns-idle-with-the-reference-tape
       (serial-prefix (nth 0 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin)))
       (cached (nth 4 (nth 3 origin))) (receiver (nth 0 (nth 3 origin)))
       (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
       (tape (nth 3 (nth 3 origin))) (pins (nth 2 origin))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement
      ts-sampled-request-inference-start ts-sampled-request-deadline ts-sampled-request-draw-history
      ts-mp-env-at acl2::car-of-nthcdr car-cons cdr-cons posp zp
      acl2::fold-consts-in-+ acl2::commutativity-of-+ fix-of-number acl2::unicity-of-0 acl2::distributivity-of-minus-over-+ acl2::inverse-of-+
      (:e posp) (:e zp) (:e equal) (:e member-equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-an-uncancelled-completion-keeps-the-session-ready
 (let* ((pin (car pins))
        (reset (ts-row-state-after powerup (list 0 first-rx)))
        (next (ts-sampled-clock-step pin model)) (after (ts-row-state-after prior pin)))
  (implies (and (consp pins) (ts-qn-bits-p pin) (bitp first-rx)
                (ts-sampled-session-reachable-p pins prior model prefix origin reset)
                (equal (nth 5 model) 1)
                (ts-sampled-clock-current-controls-agree-p pin prior model)
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
     (and (equal (nth 5 next) 0)
          (ts-sampled-session-ready-p (cadr pins) after next))))
 :hints (("Goal" :use (
    ts-sampled-clock-a-matched-nonlaunching-edge-keeps-the-idle-core-ready
    ts-sampled-clock-the-last-live-clock-establishes-the-ready-tape-and-idle-phase
    (:instance ts-sampled-clock-the-next-index-of-a-last-edge-is-its-deadline
             (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-a-last-request-clock-falls-after-the-draw-and-head
             (reset (ts-row-state-after powerup (list 0 first-rx)))))
   :in-theory (union-theories '(ts-sampled-session-reachable-p ts-sampled-session-invariant
      ts-sampled-session-tail-ready-p ts-sampled-passive-core-ready-p ts-sampled-session-ready-p
      ts-sampled-clock-launches-p (:e nfix) (:e posp) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-waiting-noncancelled-edge-keeps-the-session-ready
 (let* ((pin (car pins))
        (next (ts-sampled-clock-step pin model))
        (after (ts-row-state-after prior pin)))
  (implies (and (consp pins) (ts-qn-bits-p pin)
                (ts-sampled-session-invariant pins prior model prefix origin reset)
                (equal (nth 5 model) 0)
                (ts-sampled-clock-current-controls-agree-p pin prior model)
                (not (ts-sampled-clock-launches-p pin model))
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
     (and (equal (nth 5 next) 0)
          (ts-sampled-session-ready-p (cadr pins) after next))))
 :hints (("Goal" :use (
    ts-sampled-clock-a-matched-nonlaunching-edge-keeps-the-idle-core-ready
    ts-sampled-a-nonlaunching-idle-clock-leaves-the-fitted-controllers-idle
    ts-sampled-clock-an-idle-noncancelled-edge-maintains-the-fitted-tape
    (:instance ts-sampled-clock-a-waiting-reference-clock-maintains-zero-request-clocks (pin (car pins))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-session-ready-p
      ts-launch-agreement (:e zp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-cancelled-reached-edge-keeps-the-session-ready
 (let* ((pin (car pins))
        (next (ts-sampled-clock-step pin model))
        (after (ts-row-state-after prior pin)))
  (implies (and (consp pins) (ts-qn-bits-p pin)
                (ts-sampled-session-reachable-p pins prior model prefix origin reset)
                (ts-sampled-clock-current-controls-agree-p pin prior model)
                (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear)))
   (and (equal (nth 5 next) 0)
        (ts-sampled-session-ready-p (cadr pins) after next))))
 :hints (("Goal" :cases ((equal (nth 5 model) 0))
   :use (
      (:instance ts-sampled-clock-a-live-session-has-the-exponential-widths-for-cancel (observer model))
      (:instance ts-sampled-clock-a-ready-exponential-unit-supplies-the-cancel-widths (pin (car pins)))
      ts-sampled-clock-a-cancelled-matched-edge-establishes-an-empty-ready-session)
   :in-theory (union-theories '(ts-sampled-session-reachable-p ts-sampled-session-invariant
        ts-sampled-session-ready-p ts-sampled-clock-arithmetic-ready-p ts-launch-agreement
        posp natp zp (:e zp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-serial-pin-history-p (pins)
 (if (endp pins) t
   (let ((pin (car pins)))
     (and (equal pin (list (car pin) (cadr pin))) (ts-qn-bits-p pin)
          (ts-sampled-serial-pin-history-p (cdr pins))))))

(defthmd ts-sampled-clock-the-configured-session-is-reachable
 (let ((reset (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
  (implies (and (acl2::s14-pu-row-p row) (consp pins) (ts-sampled-serial-pin-history-p pins))
    (ts-sampled-session-reachable-p pins reset (ts-sampled-clock-start) nil nil reset)))
 :hints (("Goal" :use (ts-sampled-clock-the-configured-startup-establishes-the-session-invariant)
   :in-theory (union-theories '(ts-sampled-serial-pin-history-p ts-sampled-session-reachable-p
        ts-sampled-session-tail-ready-p posp nth endp car-cons cdr-cons
        (:e ts-sampled-clock-start) (:e posp) (:e zp) (:e binary-+) (:e equal))
        (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-each-matched-pin-keeps-the-session-reachable
 (let* ((pin (car pins))
        (reset (ts-row-state-after powerup (list 0 first-rx)))
        (after (ts-row-state-after prior pin))
        (next (ts-sampled-clock-step pin model))
        (extended (append prefix (list pin)))
        (new-origin (ts-sampled-session-next-origin pins model prefix origin)))
   (implies (and (bitp first-rx) (consp pins) (ts-sampled-serial-pin-history-p pins)
                 (ts-sampled-session-reachable-p pins prior model prefix origin reset)
                 (ts-sampled-clock-current-controls-agree-p pin prior model))
     (ts-sampled-session-reachable-p (cdr pins) after next extended new-origin reset)))
 :hints (("Goal" :cases ((equal (nth 5 model) 0)
                         (equal (nth 5 model) 1)
                         (ts-sampled-clock-launches-p (car pins) model)
                         (member-eq (ts-sampled-clock-packet-kind (car pins) model) '(:reset :clear)))
   :use (
    (:instance ts-sampled-clock-the-common-session-conditions-survive-a-matched-edge
       (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-a-launch-creates-the-live-request-witness
       (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-an-ordinary-active-edge-keeps-its-live-request-witness
       (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-an-ordinary-active-edge-maintains-passive-tail-readiness
       (reset (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-sampled-clock-a-waiting-noncancelled-edge-keeps-the-session-ready
       (reset (ts-row-state-after powerup (list 0 first-rx))))
    ts-sampled-clock-an-uncancelled-completion-keeps-the-session-ready
    (:instance ts-sampled-clock-a-cancelled-reached-edge-keeps-the-session-ready
       (reset (ts-row-state-after powerup (list 0 first-rx)))))
   :in-theory (union-theories '(ts-sampled-serial-pin-history-p ts-sampled-session-reachable-p
      ts-sampled-session-invariant ts-sampled-session-tail-ready-p ts-sampled-session-next-origin
      ts-sampled-clock-launches-p endp posp natp nfix zp (:e zp) (:e member-equal)
      (:e integerp) (:e nfix) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-sampled-clock-session-induct (pins prior model prefix origin reset)
 (if (endp pins) (list prior model prefix origin reset)
   (let ((pin (car pins)))
     (ts-sampled-clock-session-induct (cdr pins) (ts-row-state-after prior pin)
           (ts-sampled-clock-step pin model) (append prefix (list pin))
           (ts-sampled-session-next-origin pins model prefix origin) reset)))))

(defthmd ts-sampled-clock-a-reachable-session-matches-on-every-remaining-clock
 (let ((reset (ts-row-state-after powerup (list 0 first-rx))))
  (implies (and (bitp first-rx) (ts-sampled-serial-pin-history-p pins)
                 (ts-sampled-session-reachable-p pins prior model prefix origin reset))
    (ts-sampled-clock-controls-agree-p pins prior model)))
 :hints (("Goal" :induct (ts-sampled-clock-session-induct pins prior model prefix origin
                                 (ts-row-state-after powerup (list 0 first-rx)))
   :in-theory (union-theories '((:induction ts-sampled-clock-session-induct) ts-sampled-serial-pin-history-p
        ts-sampled-clock-controls-agree-p endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess))
   ("Subgoal *1/2"
    :use (ts-sampled-clock-a-reached-session-edge-matches-the-reference
          ts-sampled-clock-each-matched-pin-keeps-the-session-reachable)
    :in-theory (union-theories '(ts-sampled-session-reachable-p ts-sampled-serial-pin-history-p
        ts-sampled-clock-controls-agree-p endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-the-configured-rise-supplies-the-reset-origin
 (implies (acl2::s14-pu-row-p row)
    (and (bitp (cadddr row))
         (equal (mv-nth 0 (ts-configured-first-rise powerup fall-first row))
                (ts-row-state-after (ts-machine-cold powerup) (list 0 (cadddr row))))))
 :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first)))
    :in-theory (union-theories '(ts-configured-first-rise ts-row-state-after acl2::s14-pu-row-p mv-nth car-cons cdr-cons
        (:e mv-nth) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-configured-fit03-obeys-the-fixed-temperature-one-inference-service
 (let* ((boot (ts-configured-first-rise powerup fall-first row))
        (start (mv-nth 0 boot))
        (first-bit (svex-env-lookup "uart_tx" (mv-nth 2 boot)))
        (reference (ts-sampled-clock-start)))
  (implies (and (acl2::s14-pu-row-p row) (ts-sampled-serial-pin-history-p pins))
     (equal (cons first-bit (ts-tx-observed-wire pins start))
            (cons 1 (ts-sampled-clock-wire pins reference)))))
 :hints (("Goal" :cases ((consp pins))
    :use (
      ts-sampled-clock-the-configured-rise-supplies-the-reset-origin
      ts-sampled-clock-the-configured-session-is-reachable
      (:instance ts-sampled-clock-a-reachable-session-matches-on-every-remaining-clock
          (powerup (ts-machine-cold powerup)) (first-rx (cadddr row))
          (prior (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
          (model (ts-sampled-clock-start)) (prefix nil) (origin nil))
      ts-sampled-clock-configured-first-bit-and-reference-wire-follow-matched-controls)
    :expand ((ts-sampled-clock-controls-agree-p pins
               (mv-nth 0 (ts-configured-first-rise powerup fall-first row)) (ts-sampled-clock-start)))
    :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
