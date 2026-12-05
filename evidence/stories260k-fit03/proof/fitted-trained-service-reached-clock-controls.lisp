; The next serial edge is defined from the reached state, even if it cancels.
(in-package "SV")
(include-book "fitted-trained-service-interrupted-sampler-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(defthmd ts-service-a-live-vocabulary-clock-hands-off-typed-active-controls-even-if-the-next-edge-cancels
 (let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (lastp (and (equal (svex-eval (ts-head-clock-field :age) before) 7)
                    (equal (svex-eval (ts-head-clock-field :column) before) 63)
                    (equal (svex-eval (ts-head-clock-field :row) before) 511))))
  (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                (equal (svex-eval (ts-control-phase-form) before) 0)
                (equal (svex-eval (ts-control-cancel-form) before) 0))
    (and (equal (svex-eval (ts-control-core-busy-form) after) (if lastp 0 1))
         (equal (svex-eval (ts-control-phase-form) after) (if lastp 1 0))
         (ts-link-core-inputs-p after))))
 :hints (("Goal" :use (
      (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :busy))
      ts-head-clock-terminal-mac-starts-the-fitted-sampler
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
          (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
   :in-theory (union-theories '(ts-head-clock-model-next ts-head-clock-field ts-control-live-phase-p
       unsigned-byte-p integer-range-p (:e loghead) (:e logtail) (:e equal)
       (:e expt) (:e integerp) (:e <) (:e ts-control-core-busy-form) (:e member-equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-each-reached-vocabulary-successor-is-active-and-has-defined-serial-controls
 (let* ((n (+ 1 k))
        (first (ts-head-arithmetic-slot-env 0 pins prior))
        (env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp k) (< k 262144) (< k (len pins))
                (ts-head-clock-live-mac-p first) (equal (ts-head-clock-position first) 0)
                (equal (svex-eval (ts-control-phase-form) first) 0)
                (ts-head-clock-uncanceled-window-p pins prior 0))
    (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
         (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
         (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
     (:instance ts-head-maximum-indexed-head-clock-is-live (n k))
     (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge (n k))
     (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n k))
     (:instance ts-head-clock-state-after-uses-the-two-pin-bits
       (pins (nth k pins)) (prior (ts-head-arithmetic-slot-state k pins prior)))
     (:instance ts-service-a-live-vocabulary-clock-hands-off-typed-active-controls-even-if-the-next-edge-cancels
       (rst (car (nth k pins))) (rx (cadr (nth k pins)))
       (next-rst (car (nth (+ 1 k) pins))) (next-rx (cadr (nth (+ 1 k) pins)))
       (prior (ts-head-arithmetic-slot-state k pins prior))))
    :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-service-core-idle-p ts-service-core-completion-p
        natp fix-of-number acl2::commutativity-of-+ (:e equal) (:e <))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-a-product-prefix-with-at-least-two-clocks-starts-before-digit-63
 (implies (and (consp history) (consp (cdr history)) (integerp k)
               (<= (+ k (len history)) 64))
  (< k 63))
 :hints (("Goal" :expand ((len history) (len (cdr history)))
    :in-theory (union-theories '((:type-prescription len) (:e binary-+) (:e <)
          acl2::fold-consts-in-+ acl2::associativity-of-+ acl2::commutativity-of-+)
      (theory 'minimal-theory))))))

(defthmd ts-service-an-interrupted-product-prefix-reaches-typed-active-controls
 (let* ((before (ts-row-edge-env (caar history) (cadar history) prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
  (implies (and (consp history)
                (<= (+ k (len history)) 64)
                (ts-product-clock-ready-p k total word work before)
                (ts-head-clock-uncanceled-window-p history prior pos))
    (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
         (equal (svex-eval (ts-control-phase-form) after) (if (equal (+ k (len history)) 64) 8 7))
         (ts-link-core-inputs-p after))))
 :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
    :in-theory (union-theories '((:induction ts-product-clock-run-induction)
       endp len car-cons cdr-cons (:e consp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors))
   ("Subgoal *1/2" :cases ((consp (cdr history)))
    :use (ts-service-a-product-prefix-with-at-least-two-clocks-starts-before-digit-63
          ts-product-clock-live-window-supplies-pins-and-next-cancellation
          ts-product-clock-next-index-and-shift-remain-in-range
          (:instance ts-head-clock-state-after-uses-the-two-pin-bits
             (pins (car history)))
          (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
             (rst (caar history)) (rx (cadar history)) (next-rst (caadr history)) (next-rx (cadadr history)))
          (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
             (rst (caar history)) (rx (cadar history)))
          (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
             (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (car history))))))
    :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p
       ts-product-clock-logtail-one-is-floor-half ts-row-replay
       unsigned-byte-p integer-range-p ts-service-core-idle-p
       posp natp zp endp len (:type-prescription len)
       acl2::nfix-when-natp acl2::fold-consts-in-+ acl2::commutativity-of-+
       acl2::associativity-of-+ fix-of-number acl2::unicity-of-0 car-cons cdr-cons
       (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal) (:e <) (:e binary-+) (:e expt))
      (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors))
   ("Subgoal *1/1" :in-theory (union-theories '(endp) (theory 'minimal-theory)))))

(defthmd ts-service-a-live-draw-sum-hands-off-typed-active-controls
 (let ((before (ts-row-edge-env rst rx prior))
       (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 5 t before)
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) before))
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) before)))
   (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
        (equal (svex-eval (ts-control-phase-form) after) 6)
        (ts-link-core-inputs-p after))))
 :hints (("Goal" :use (ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
       (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-live-draw-rotation-hands-off-typed-active-controls
 (let ((before (ts-row-edge-env rst rx prior))
       (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 6 t before)
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) before))
         (unsigned-byte-p 64 (svex-eval (ts-draw-sum-word) before)))
   (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
        (equal (svex-eval (ts-control-phase-form) after) 7)
        (ts-link-core-inputs-p after))))
 :hints (("Goal" :use (ts-draw-live-rotation-captures-the-draw-word-and-retains-the-total
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
       (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-reached-cdf-controls-identify-the-final-crossing-and-next-idle-clock
 (let ((env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (<= n 1024) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior 0)
                (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
   (and (equal (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                      (svex-eval (ts-control-phase-form) env))
               (equal n 1024))
        (equal (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                            (svex-eval (ts-settings-commit-row-field) env))
               (equal n 1023)))))
 :hints (("Goal" :use (
     ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target
     ts-cdf-clock-timeline-arithmetic
     ts-tape-cdf-address-is-the-last-crossing-only-at-1023
     (:instance ts-cdf-commit-is-one-exactly-on-row-511 (env (ts-head-arithmetic-slot-env n pins prior))))
   :cases ((equal n 1024))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-service-core-idle-p ts-service-core-completion-p
       natp member-equal unsigned-byte-p integer-range-p acl2::loghead-identity
       ts-settings-commit-row-field ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
       ts-row-eval-of-integer (:e integerp) (:e ts-cdf-clock-phase-at) (:e expt) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
  (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (implies (and (consp pins) (and (bitp (caar pins)) (bitp (cadar pins)) (ts-link-core-inputs-p (ts-row-edge-env (caar pins) (cadar pins) prior))) (ts-link-agreement-p pins prior receiver regs transmitter))
       (and (ts-uart-service-controls-defined-p env) (ts-parser-interface-defined-p env) (ts-tx-clock-defined-p env)
            (unsigned-byte-p 9 (svex-eval (ts-link-commit-payload) env)))))
  :hints (("Goal" :use ((:instance ts-uart-service-controls-and-receiver-type-all-parser-inputs (rst (caar pins)) (rx (cadar pins)))
                        (:instance ts-link-transmitter-and-core-supply-the-receiver-service-controls (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
                        (:instance ts-link-transmitter-and-reset-memory-satisfy-the-transmit-clock-guard (env (ts-row-edge-env (caar pins) (cadar pins) prior))))

            :in-theory (union-theories '(ts-link-agreement-p ts-link-core-inputs-p ts-tx-clock-defined-p endp)
                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-one-typed-edge-matches-the-fitted-wire-and-next-serial-state
  (let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (env (ts-row-edge-env rst rx prior))
         (row (ts-link-core-row rst rx env)) (packet (ts-link-packet-row row transmitter))
         (next (ts-link-software-state-after row receiver regs transmitter)))
    (implies (and (consp pins) (and (bitp (caar pins)) (bitp (cadar pins)) (ts-link-core-inputs-p (ts-row-edge-env (caar pins) (cadar pins) prior))) (ts-link-agreement-p pins prior receiver regs transmitter))
       (and (ts-link-agreement-p (cdr pins) (ts-row-state-after prior p) (car next) (cadr next) (caddr next))
            (equal (ts-tx-pad-sample prior p) (s14-wire-level (caddr next)))
            (equal (ts-packet-control-row rst rx env) packet))))
  :hints (("Goal" :use (ts-service-current-core-and-registers-satisfy-the-clock-hypotheses
            ts-uart-the-next-pin-clock-has-the-reference-receiver-and-known-reset-level
            (:instance ts-link-pins-core-and-independently-decoded-command-supply-every-reply-field (rst (caar pins)) (rx (cadar pins)))
            (:instance ts-tx-one-clock-supplies-the-next-transmitter-and-pad (pin (car pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-parser-physical-edge-preserves-all-seven-register-types (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-packet-model-physical-registers-follow-the-software-packet-step (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-link-next-transmitter-registers-remain-typed (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
            (:instance ts-link-following-clock-retains-all-transmitter-types (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))

         :in-theory (union-theories '(ts-link-agreement-p ts-link-software-state-after ts-tx-pad-sample
                ts-link-first-two-core-values-are-the-pin-samples ts-link-three-core-controls-and-transmitter-supply-the-command-row
                car-cons cdr-cons endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-current-parser-and-core-supply-binary-interface-values
 (let* ((rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx prior)) (row (ts-link-core-row rst rx env)))
   (implies (and (consp pins) (and (bitp (caar pins)) (bitp (cadar pins)) (ts-link-core-inputs-p (ts-row-edge-env (caar pins) (cadar pins) prior)))
                 (ts-link-agreement-p pins prior receiver regs transmitter))
     (ts-service-binary-parser-inputs-p row (nth 6 receiver) regs transmitter)))
 :hints (("Goal"
   :use ((:instance ts-uart-reference-byte-is-present-on-the-valid-clock (s (s14-fitted-receiver-view prior))))
   :in-theory (union-theories '(ts-link-agreement-p ts-service-binary-parser-inputs-p ts-link-core-inputs-p
      ts-link-core-row ts-packet-model-state ts-parser-registers-defined-p ts-link-transmitter-typed-p ts-tx-view
      ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one s14-rxp s14-rx-widths
      svexlist-eval endp nth car-cons cdr-cons (:e ts-parser-register-fields) (:e ts-parser-register-forms)
      (:e ts-tx-fields-at) (:e append) (:e zp) (:e consp) (:e endp) (:e natp) (:e nfix)
      (:e binary-+) (:e equal) (:e cons) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-one-typed-edge-matches-the-canonical-protocol-step
 (let* ((rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx prior))
        (row (ts-service-canonical-core-row (ts-link-core-row rst rx env)))
        (next (ts-link-software-state-after row receiver regs transmitter)))
   (implies (and (consp pins) (and (bitp (caar pins)) (bitp (cadar pins)) (ts-link-core-inputs-p (ts-row-edge-env (caar pins) (cadar pins) prior)))
                 (ts-link-agreement-p pins prior receiver regs transmitter))
     (and (ts-link-agreement-p (cdr pins) (ts-row-state-after prior (car pins)) (car next) (cadr next) (caddr next))
          (equal (ts-tx-pad-sample prior (car pins)) (s14-wire-level (caddr next))))))
 :hints (("Goal" :use (
      ts-service-the-current-parser-and-core-supply-binary-interface-values
      (:instance ts-service-the-protocol-step-uses-only-idleness-the-completion-marker-and-its-token
         (row (ts-link-core-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior))))
      ts-service-one-typed-edge-matches-the-fitted-wire-and-next-serial-state)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-fitted-idle-clock-has-the-canonical-idle-row
 (implies (and (equal (svex-eval (ts-control-core-busy-form) env) 0)
               (equal (svex-eval (ts-control-phase-form) env) 0))
   (equal (ts-service-canonical-core-row (ts-link-core-row rst rx env))
          (ts-service-model-core-row rst rx nil nil 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-service-canonical-core-row ts-service-model-core-row
     ts-service-core-idle-p ts-service-core-completion-p ts-link-core-row nth car-cons cdr-cons
     (:e natp) (:e zp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)))))

(defthmd ts-service-a-typed-idle-edge-runs-the-idle-protocol-step
 (let* ((p (car pins))
        (rst (car p)) (rx (cadr p))
        (env (ts-row-edge-env rst rx prior))
        (next (ts-link-software-state-after
                (ts-service-model-core-row rst rx nil nil 0) receiver regs transmitter)))
  (implies (and (consp pins) (bitp rst) (bitp rx)
                (equal (svex-eval (ts-control-core-busy-form) env) 0)
                (equal (svex-eval (ts-control-phase-form) env) 0)
                (ts-link-agreement-p (list p next-pin) prior receiver regs transmitter))
    (and (ts-link-core-history-p (list p) prior)
         (ts-link-agreement-p (list next-pin) (ts-row-state-after prior p)
                              (car next) (cadr next) (caddr next))
         (equal (ts-tx-pad-sample prior p) (s14-wire-level (caddr next))))))
 :hints (("Goal" :use (
     (:instance ts-service-a-fitted-idle-clock-has-the-canonical-idle-row
        (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
     (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
        (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
     (:instance ts-service-one-typed-edge-matches-the-canonical-protocol-step
        (pins (list (car pins) next-pin))))
    :in-theory (union-theories '(ts-link-core-history-p ts-link-agreement-p
       endp nth car-cons cdr-cons (:e endp) (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr)
       (:e unsigned-byte-p) (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
