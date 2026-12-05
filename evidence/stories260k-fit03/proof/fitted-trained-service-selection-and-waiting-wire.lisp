; The selected-token frontier and the configured waiting-state UART trace.
(in-package "SV")
(include-book "fitted-trained-service-reference-startup-and-engine-readiness"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (defthmd ts-tailbus-slot-env
 (equal (ts-head-arithmetic-slot-env n pins prior) (ts-mp-env-at n pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-mp-env-at ts-qn-env ts-last-indexed-slot-state-is-the-original-clock-state)
  (theory 'minimal-theory))))))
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

(local (defthmd ts-service-reached-product-window-clocks-have-the-fitted-states
 (let* ((history (ts-fb-ticks n 268290 pins))
        (product (ts-mp-state-at 268290 pins prior)))
  (implies (and (posp n) (<= n 64) (ts-nc-live-window-p (+ 268290 n) pins prior))
   (and (ts-nc-live-window-p 268290 pins prior) (equal (len history) n)
        (ts-head-clock-uncanceled-window-p history product 0)
        (equal (ts-row-replay history product) (ts-mp-state-at (+ 268290 n) pins prior)))))
 :hints (("Goal" :use (
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 268290 n)) (i 268290))
      (:instance ts-service-any-reached-clock-span-preserves-its-states (k 268290)))
    :in-theory (union-theories '(posp natp (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-a-positive-product-prefix-has-at-least-one-pin-sample
 (implies (posp n) (consp (ts-fb-ticks n k pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n k pins))
   :in-theory (union-theories '(posp zp (:e consp) (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-service-reached-product-edge-uses-its-original-prefix-and-starting-draw
 (let* ((draw (ts-mp-env-at 268288 pins prior))
        (env (ts-mp-env-at (+ 268290 n) pins prior))
        (total (svex-eval (ts-mass-scan-total-form) draw))
        (word (acl2::ts-draw (ts-last-observed-words pins prior))))
  (implies (and (posp n) (<= n 64) (ts-nc-live-window-p (+ 268290 n) pins prior)
                (ts-last-ready-p pins prior)
                (equal (svex-eval (ts-control-phase-form) draw) 5)
                (equal (svex-eval (ts-control-core-busy-form) draw) 0)
                (unsigned-byte-p 40 total))
   (and (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (equal (svex-eval (ts-control-phase-form) env) (if (equal n 64) 8 7))
        (ts-link-core-inputs-p env)
        (implies (equal n 64)
           (ts-cdf-clock-contacts-at 0 (acl2::ts-product-clock-loop 64 word total 0) env)))))
 :hints (("Goal" :use (
      ts-service-reached-product-window-clocks-have-the-fitted-states
      (:instance ts-service-a-positive-product-prefix-has-at-least-one-pin-sample (k 268290))
      (:instance ts-service-product-start-numerics-come-from-the-two-elapsed-draw-clocks
         (history (ts-fb-ticks n 268290 pins)))
      (:instance ts-service-an-interrupted-product-prefix-reaches-typed-active-controls
         (k 0) (work 0) (pos 0) (history (ts-fb-ticks n 268290 pins))
         (total (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)))
         (word (acl2::ts-draw (ts-last-observed-words pins prior)))
         (prior (ts-mp-state-at 268290 pins prior))
         (next-rst (car (nth (+ 268290 n) pins))) (next-rx (cadr (nth (+ 268290 n) pins))))
      (:instance ts-service-a-full-qualified-product-initializes-the-cumulative-scan
         (history (ts-fb-ticks n 268290 pins))
         (total (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)))
         (word (acl2::ts-draw (ts-last-observed-words pins prior)))
         (prior (ts-mp-state-at 268290 pins prior))
         (next-rst (car (nth (+ 268290 n) pins))) (next-rx (cadr (nth (+ 268290 n) pins)))))
    :in-theory (union-theories '(ts-mp-env-at ts-qn-env posp natp fix-of-number acl2::unicity-of-0
       (:e natp) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-service-the-elapsed-cdf-clock-count-determines-active-and-completion-markers
 (let ((env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (<= n 1024)
                (ts-nc-live-window-p n pins prior)
                (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
   (and (equal (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                      (svex-eval (ts-control-phase-form) env))
               (equal n 1024))
        (equal (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                            (svex-eval (ts-settings-commit-row-field) env))
               (equal n 1023)))))
 :hints (("Goal" :use (
     ts-service-the-reached-cdf-prefix-has-the-original-clock-contacts
     ts-cdf-clock-timeline-arithmetic
     ts-tape-cdf-address-is-the-last-crossing-only-at-1023
     (:instance ts-cdf-commit-is-one-exactly-on-row-511 (env (ts-head-arithmetic-slot-env n pins prior))))
   :cases ((equal n 1024))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-service-core-idle-p ts-service-core-completion-p
       natp member-equal unsigned-byte-p integer-range-p acl2::loghead-identity
       ts-settings-commit-row-field ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
       ts-row-eval-of-integer (:e integerp) (:e ts-cdf-clock-phase-at) (:e expt) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-reached-cdf-phase-types-the-command-controls-before-token-selection
 (let ((env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (<= n 1024)
                (ts-nc-live-window-p n pins prior)
                (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
   (and (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env))
        (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) env)))))
 :hints (("Goal" :use (
     ts-service-the-reached-cdf-prefix-has-the-original-clock-contacts
     ts-cdf-clock-timeline-arithmetic)
   :cases ((equal n 1024))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-packet-model-effective-commit-row
       natp unsigned-byte-p integer-range-p member-equal
       (:e ts-cdf-clock-phase-at) (:e expt) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-reached-selection-clock-supplies-its-actual-command-geometry
 (let* ((draw (ts-mp-env-at 268288 pins prior))
        (end (ts-mp-env-at (+ 268354 n) pins prior))
        (slice (nthcdr 268354 pins)) (start (ts-mp-state-at 268354 pins prior))
        (total (svex-eval (ts-mass-scan-total-form) draw))
        (target (acl2::ts-product-clock-loop 64 (acl2::ts-draw (ts-last-observed-words pins prior)) total 0)))
  (implies (and (natp n) (<= n 1024) (ts-nc-live-window-p (+ 268354 n) pins prior)
                (ts-last-ready-p pins prior)
                (equal (svex-eval (ts-control-phase-form) draw) 5)
                (equal (svex-eval (ts-control-core-busy-form) draw) 0)
                (unsigned-byte-p 40 total))
   (and (ts-cdf-clock-contacts-at 0 target (ts-mp-env-at 0 slice start))
        (equal (svex-eval (ts-control-core-busy-form) end) 0)
        (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) end))
        (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) end))
        (equal (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) end)
                                      (svex-eval (ts-control-phase-form) end))
               (equal n 1024))
        (equal (ts-service-core-completion-p (svex-eval (ts-control-phase-form) end)
                                            (svex-eval (ts-settings-commit-row-field) end))
               (equal n 1023)))))
 :hints (("Goal" :use (
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 268354 n)) (i 268354))
      (:instance ts-service-reached-product-edge-uses-its-original-prefix-and-starting-draw (n 64))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 268354))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 268354) (j 0))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 268354) (j n))
      (:instance ts-service-the-reached-cdf-phase-types-the-command-controls-before-token-selection
         (pins (nthcdr 268354 pins)) (prior (ts-mp-state-at 268354 pins prior))
         (target (acl2::ts-product-clock-loop 64 (acl2::ts-draw (ts-last-observed-words pins prior))
                            (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)) 0)))
      (:instance ts-service-the-elapsed-cdf-clock-count-determines-active-and-completion-markers
         (pins (nthcdr 268354 pins)) (prior (ts-mp-state-at 268354 pins prior))
         (target (acl2::ts-product-clock-loop 64 (acl2::ts-draw (ts-last-observed-words pins prior))
                             (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)) 0))))
    :in-theory (union-theories '(ts-tailbus-slot-env natp fix-of-number
       acl2::commutativity-of-+ acl2::unicity-of-0 (:e natp) (:e posp) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-the-next-uncancelled-binary-pin-extends-the-live-request
 (implies (and (natp n) (ts-nc-live-window-p n pins prior)
               (ts-qn-bits-p (nth n pins))
               (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at n pins prior)) 0))
   (ts-nc-live-window-p (1+ n) pins prior))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ n) pins prior))
   :in-theory (union-theories '(natp posp zp fix-of-number acl2::fold-consts-in-+ acl2::unicity-of-0
       (:e natp) (:e zp) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-an-uncancelled-last-clock-produces-the-exact-sample-and-rng-successor
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit))
        (n (1- end))
        (env (ts-mp-env-at n pins start))
        (out (ts-mp-state-at end pins start))
        (draw-history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset draw-history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
                (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (ts-nc-live-window-p n pins start) (ts-qn-bits-p (nth n pins))
                (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) env) 1)
        (equal (svex-eval (ts-lpos-tape-write-contact) env) 1)
        (equal (list (svex-eval (ts-cdf-tape-payload) env) (ts-last-stored-generator out))
               (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape words))
        (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env)))))
 :hints (("Goal" :use (
      (:instance ts-service-the-next-uncancelled-binary-pin-extends-the-live-request
         (n (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))))
         (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
      ts-issue-an-accepted-live-step-commits-its-fresh-sample-without-operand-assumptions
      (:instance ts-tape-the-fresh-sampled-token-fits-the-fitted-tape-word
        (words (ts-history-words-from-reset
                  (ts-lpos-request-serial-history serial-prefix rst rx cached (ts-lpos-request-limit regs) pins)
                  (ts-row-state-after powerup (list 0 first-rx)))) ))
   :in-theory (union-theories '(natp fix-of-number acl2::fold-consts-in-+ acl2::commutativity-of-+
      car-cons cdr-cons acl2::unicity-of-0 (:e natp) (:e car) (:e cdr) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-clock-launches-p (pin model)
 (let* ((packet (ts-link-packet-row (ts-sampled-clock-interface pin model) (nth 2 model)))
        (byte (nth 6 (nth 0 model))))
   (and (zp (nfix (nth 5 model))) (ts-launch-packet-p packet byte (nth 1 model)))))

(defun ts-sampled-clock-waiting-history-p (pins model)
 (if (endp pins) t
   (and (ts-qn-bits-p (car pins))
        (not (ts-sampled-clock-launches-p (car pins) model))
        (ts-sampled-clock-waiting-history-p (cdr pins) (ts-sampled-clock-step (car pins) model)))))

(defthmd ts-sampled-clock-a-waiting-reference-clock-maintains-zero-request-clocks
 (implies (and (equal (nth 5 model) 0)
               (not (ts-sampled-clock-launches-p pin model)))
   (equal (nth 5 (ts-sampled-clock-step pin model)) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-step ts-sampled-clock-launches-p
       nth car-cons cdr-cons (:e nfix) (:e zp) (:e posp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-a-zero-request-clock-has-the-idle-interface
 (implies (equal (nth 5 model) 0)
   (equal (ts-sampled-clock-interface pin model) (ts-service-model-core-row (car pin) (cadr pin) nil nil 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-sampled-clock-interface posp
      (:e zp) (:e nfix) (:e equal) (:e integerp) (:e <))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-the-idle-hardware-and-model-agree-on-the-current-serial-edge
 (let* ((env (ts-qn-env pin prior))
        (rst (car pin)) (rx (cadr pin)))
  (implies (and (bitp rst) (bitp rx) (equal (nth 5 model) 0)
          (equal (svex-eval (ts-control-core-busy-form) env) 0)
          (equal (svex-eval (ts-control-phase-form) env) 0))
    (ts-sampled-clock-current-controls-agree-p pin prior model)))
 :hints (("Goal" :use (
       (:instance ts-service-a-fitted-idle-clock-has-the-canonical-idle-row (rst (car pin)) (rx (cadr pin)) (env (ts-qn-env pin prior)))
       (:instance ts-sampled-a-zero-request-clock-has-the-idle-interface)
       (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
           (env (ts-qn-env pin prior))))
   :in-theory (union-theories '(ts-qn-env ts-sampled-clock-current-controls-agree-p unsigned-byte-p integer-range-p
         (:e expt) (:e equal) (:e integerp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-a-nonlaunching-idle-clock-leaves-the-fitted-controllers-idle
 (let* ((pin (car pins))
        (env (ts-qn-env pin prior))
        (after (ts-qn-env (cadr pins) (ts-row-state-after prior pin))))
  (implies (and (consp pins) (ts-qn-bits-p pin) (equal (nth 5 model) 0)
                (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (equal (svex-eval (ts-control-phase-form) env) 0)
                (not (ts-sampled-clock-launches-p pin model))
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
   (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
        (equal (svex-eval (ts-control-phase-form) after) 0))))
 :hints (("Goal" :use (
      (:instance ts-sampled-clock-the-idle-hardware-and-model-agree-on-the-current-serial-edge (pin (car pins)))
      (:instance ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
        (receiver (nth 0 model)) (regs (nth 1 model)) (transmitter (nth 2 model)))
      (:instance ts-sampled-a-zero-request-clock-has-the-idle-interface (pin (car pins)))
      (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
      (:instance ts-inactive-a-decoded-step-or-pre-head-clock-leaves-the-sampler-idle
        (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-launch-idle-core-busy-bit-is-exactly-the-software-step-decision
        (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-link-three-core-controls-and-transmitter-supply-the-command-row
        (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-packet-model-effective-commit-row (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-link-agreement-p
       ts-sampled-clock-current-controls-agree-p ts-sampled-clock-launches-p
       ts-launch-observe ts-head-clock-field ts-service-model-core-row ts-link-packet-row ts-packet-control-row ts-link-core-row
       ts-link-serializer-state-supplies-the-command-parsers-sending-flag
       nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e nfix) (:e zp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-sampled-waiting-induction (pins prior model)
 (if (endp pins) (list prior model)
   (ts-sampled-waiting-induction (cdr pins) (ts-row-state-after prior (car pins))
                                 (ts-sampled-clock-step (car pins) model)))))

(defthmd ts-sampled-a-waiting-prefix-maintains-control-agreement-on-every-clock
 (let ((env (ts-qn-env (car pins) prior)))
  (implies (and (ts-sampled-clock-waiting-history-p pins model) (equal (nth 5 model) 0)
                (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (equal (svex-eval (ts-control-phase-form) env) 0)
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
    (ts-sampled-clock-controls-agree-p pins prior model)))
 :hints (("Goal" :induct (ts-sampled-waiting-induction pins prior model)
    :in-theory (union-theories '((:induction ts-sampled-waiting-induction)
       ts-sampled-clock-waiting-history-p ts-sampled-clock-controls-agree-p
       endp car-cons cdr-cons (:e equal) (:e consp) (:e endp) (:e car) (:e cdr))
      (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors))
   ("Subgoal *1/2" :use (
       (:instance ts-sampled-clock-a-waiting-reference-clock-maintains-zero-request-clocks (pin (car pins)))
       (:instance ts-sampled-clock-the-idle-hardware-and-model-agree-on-the-current-serial-edge (pin (car pins)))
       ts-sampled-clock-matched-controls-preserve-the-uart-state-and-pin
       ts-sampled-a-nonlaunching-idle-clock-leaves-the-fitted-controllers-idle)
    :expand ((ts-sampled-clock-waiting-history-p pins model)
             (ts-sampled-clock-controls-agree-p pins prior model))
    :in-theory (union-theories '(ts-qn-bits-p car-cons cdr-cons (:e consp) (:e equal) (:e endp))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-a-waiting-history-types-its-first-pin-pair
 (implies (and (consp pins) (ts-sampled-clock-waiting-history-p pins model))
   (and (bitp (caar pins)) (bitp (cadar pins))))
 :hints (("Goal" :expand ((ts-sampled-clock-waiting-history-p pins model))
   :in-theory (union-theories '(ts-qn-bits-p endp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sampled-the-configured-service-wire-matches-the-model-on-all-waiting-prefixes
 (let* ((boot (ts-configured-first-rise powerup fall-first row))
        (start (mv-nth 0 boot))
        (first-bit (svex-env-lookup "uart_tx" (mv-nth 2 boot)))
        (reference (ts-sampled-clock-start)))
  (implies (and (acl2::s14-pu-row-p row) (ts-sampled-clock-waiting-history-p pins reference))
    (equal (cons first-bit (ts-tx-observed-wire pins start))
           (cons 1 (ts-sampled-clock-wire pins reference)))))
 :hints (("Goal" :cases ((consp pins))
   :use (ts-sampled-clock-configured-first-bit-and-reference-wire-follow-matched-controls
     ts-service-configured-startup-establishes-idle-tape-and-serial-state
     (:instance ts-sampled-a-waiting-history-types-its-first-pin-pair (model (ts-sampled-clock-start)))
     (:instance ts-sampled-a-waiting-prefix-maintains-control-agreement-on-every-clock
       (prior (mv-nth 0 (ts-configured-first-rise powerup fall-first row))) (model (ts-sampled-clock-start))))
   :expand ((ts-sampled-clock-waiting-history-p pins (ts-sampled-clock-start)))
   :in-theory (union-theories '(ts-sampled-clock-start ts-sampled-clock-controls-agree-p ts-qn-env
       ts-qn-bits-p endp nth car-cons cdr-cons (:e acl2::tp-rx-reset) (:e ts-sampled-clock-start)
       (:e zp) (:e binary-+) (:e endp) (:e car) (:e cdr) (:e equal) (:e consp))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-canonical-sampler-controls-preserve-each-seed-action
 (equal (ts-packet-command-step (ts-link-packet-row (ts-service-canonical-core-row row) tx) byte regs)
        (ts-packet-command-step (ts-link-packet-row row tx) byte regs))
 :hints (("Goal" :in-theory (union-theories '(ts-packet-command-step ts-uart-command-step
    ts-link-packet-row ts-service-canonical-core-row ts-service-model-core-row
    ts-service-core-idle-p ts-service-core-completion-p
    nth car-cons cdr-cons endp member-equal
    (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr) (:e endp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-service-the-busy-phase-and-row-type-the-parser-before-token-selection
 (let* ((pin (car pins))
        (env (ts-qn-env pin prior)))
  (implies (and (ts-qn-bits-p pin)
                (ts-link-agreement-p pins prior receiver regs transmitter)
                (unsigned-byte-p 1 (svex-eval (ts-control-core-busy-form) env))
                (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env))
                (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) env)))
   (ts-parser-interface-defined-p env)))
 :hints (("Goal" :use (
      (:instance ts-uart-service-controls-and-receiver-type-all-parser-inputs (rst (caar pins)) (rx (cadar pins))))
    :in-theory (union-theories '(ts-link-agreement-p ts-link-transmitter-typed-p ts-tx-fields-at
       ts-uart-service-controls-defined-p ts-uart-known-bits-have-width-one ts-product-clock-defined-operands-p
       ts-qn-env ts-qn-bits-p endp car-cons cdr-cons binary-append (:e binary-append) (:e ts-tx-field)
       (:e ts-row-pre-contact-term) (:e natp) (:e equal) (:e car) (:e cdr) (:e consp) (:e endp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-cancel-decision-is-available-before-the-response-token
 (let* ((pin (car pins)) (rst (car pin)) (rx (cadr pin))
        (env (ts-qn-env pin prior))
        (raw (ts-link-core-row rst rx env))
        (packet (ts-link-packet-row (ts-service-canonical-core-row raw) transmitter)))
  (implies (and (ts-qn-bits-p pin)
      (ts-link-agreement-p pins prior receiver regs transmitter)
      (unsigned-byte-p 1 (svex-eval (ts-control-core-busy-form) env))
      (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env))
      (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) env)))
   (equal (svex-eval (ts-control-cancel-form) env)
      (if (member-eq (car (ts-packet-command-step packet (nth 6 receiver) regs)) '(:reset :clear)) 1 0))))
 :hints (("Goal" :use (
      ts-service-the-busy-phase-and-row-type-the-parser-before-token-selection
      (:instance ts-service-a-fitted-cancel-bit-matches-the-independent-parser-action (rst (caar pins)) (rx (cadar pins)))
      (:instance ts-sampled-clock-canonical-sampler-controls-preserve-each-seed-action
         (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior)))
         (tx transmitter) (byte (nth 6 receiver)))
      (:instance ts-link-three-core-controls-and-transmitter-supply-the-command-row
         (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
   :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-link-agreement-p (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
