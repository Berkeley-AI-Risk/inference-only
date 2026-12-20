(in-package "SV")

(include-book "uart-parser-state-from-pin-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-request-refusal-effects" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-uart-refusal-pin (name k outs)
  (fq468-projection-tile-pin name (fq565-uart-refusal-ports-fsm-output-map) k outs))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (make-event
  '(def-svtv-generalized-thm fq565-defined-decoded-request-has-no-unknown-bit
     :svtv fq565-uart-refusal-ports :svtv-spec fq565-uart-refusal-spec
     :input-vars (rst-low rst-rise rst-after) :spec-override-vars ()
     :override-vars (received expected opcode low high)
     :unsigned-byte-hyps t :output-vars (unknown-seen)
     :concl (equal unknown-seen 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-known-decoded-request-fields-deassert-the-unknown-guard
     :svtv-spec-thmname fq565-defined-decoded-request-has-no-unknown-bit
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq565-uart-decoded-final-byte-p (snapshot)
  (and (equal (nth 5 (first snapshot)) 1)
       (equal (first (second snapshot)) 4)))

(defund fq565-uart-decoded-refusal-kind (snapshot)
  (b* (((list receiver (list & expected opcode low high)) snapshot))
    (fq565-uart-request-refusal-code (nth 4 receiver) expected opcode low high 0)))

(defund fq565-uart-decoded-clear-p (snapshot)
  (b* (((list receiver (list & expected opcode low high)) snapshot))
    (fq565-uart-waiting-clear-request-p (nth 4 receiver) expected opcode low high 0)))

(local
 (defthm fq565-uart-refusal-probes-observe-the-same-decoder-state
   (b* (((list receiver (list index expected opcode low high))
         (fq565-uart-receiver-and-request-at k outs))
        ((list phase pending result) (fq565-uart-receive-mode-at k outs)))
     (and (equal (fq565-uart-refusal-pin 'phase-seen k outs) phase)
          (equal (fq565-uart-refusal-pin 'pending-seen k outs) pending)
          (equal (fq565-uart-refusal-pin 'result-seen k outs) result)
          (equal (fq565-uart-refusal-pin 'valid-seen k outs) (nth 5 receiver))
          (equal (fq565-uart-refusal-pin 'received-seen k outs) (nth 4 receiver))
          (equal (fq565-uart-refusal-pin 'index-seen k outs) index)
          (equal (fq565-uart-refusal-pin 'expected-seen k outs) expected)
          (equal (fq565-uart-refusal-pin 'opcode-seen k outs) opcode)
          (equal (fq565-uart-refusal-pin 'low-seen k outs) low)
          (equal (fq565-uart-refusal-pin 'high-seen k outs) high)))
   :hints (("Goal"
            :use fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
            :in-theory (e/d (fq565-uart-refusal-pin fq565-uart-receiver-and-request-at fq565-uart-receive-mode-at
                             fq468-uart-request-prefix-at fq468-uart-request-prefix-pin
                             fq468-projection-tile-pin
                             (:e fq565-uart-refusal-ports-fsm-output-map)
                             (:e fq468-uart-request-prefix-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons fq468-uart-rx-state-at))
            :do-not-induct t))
   :rule-classes nil))

(defund fq565-uart-no-command-offer-at (k outs)
  (and (equal (fq565-uart-refusal-pin 'next-command-valid k outs) 0)
       (equal (fq565-uart-refusal-pin 'next-append k outs) 0)
       (equal (fq565-uart-refusal-pin 'next-step k outs) 0)
       (equal (fq565-uart-refusal-pin 'next-clear k outs) 0)
       (equal (fq565-uart-refusal-pin 'next-guard-clear k outs) 0)
       (equal (fq565-uart-refusal-pin 'next-ddr-clear k outs) 0)))

(local
 (defthm fq565-g50-a-decoded-request-with-defined-fields-determines-its-refusal-effects
   (let* ((outs (fq468-outputs envs initst))
          (snapshot (fq565-uart-receiver-and-request-at k outs))
          (mode (fq565-uart-receive-mode-at k outs))
          (refusal (fq565-uart-decoded-refusal-kind snapshot))
          (next (+ 2 k)))
     (implies (and (fq565-uart-parser-pad-clock k envs outs)
                   (fq468-clock (fq565-uart-refusal-ports-fsm-constraints) k envs outs)
                   (fq565-uart-receiver-and-request-defined-p snapshot)
                   (fq565-uart-decoded-final-byte-p snapshot))
              (and (implies (and (equal (first mode) 0) refusal)
                            (and (fq565-uart-no-command-offer-at next outs)
                                 (equal (fq565-uart-refusal-pin 'next-tx-valid next outs) 1)
                                 (equal (fq565-uart-refusal-pin 'next-kind next outs) refusal)
                                 (equal (fq565-uart-refusal-pin 'next-response-token next outs) 0)
                                 (equal (fq565-uart-refusal-pin 'next-response-index next outs) 0)))
                   (implies (and (equal mode '(2 0 0)) (not (fq565-uart-decoded-clear-p snapshot)))
                            (and (fq565-uart-no-command-offer-at next outs)
                                 (equal (fq565-uart-refusal-pin 'next-tx-valid next outs) 0)
                                 (equal (fq565-uart-refusal-pin 'next-pending next outs) 0)
                                 (equal (fq565-uart-refusal-pin 'next-phase next outs) 2))))))
   :hints (("Goal"
            :use ((:instance fq565-uart-refusal-probes-observe-the-same-decoder-state
                    (outs (fq468-outputs envs initst)))
                  (:instance fq565-g50-known-decoded-request-fields-deassert-the-unknown-guard
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq565-g50-a-refused-uart-request-selects-only-the-protocol-error-reply
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq565-g50-the-outstanding-step-ignores-every-final-byte-except-a-valid-clear
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq565-uart-parser-pad-clock fq468-uart-request-prefix-sampled-clock
                             fq565-uart-receiver-and-request-defined-p fq468-uart-rx-defined-state
                             fq565-uart-refusal-pin fq468-projection-tile-pin fq468-clock fq468-outputs
                             fq565-uart-decoded-final-byte-p fq565-uart-decoded-refusal-kind
                             fq565-uart-decoded-clear-p fq565-uart-no-command-offer-at
                             (:e fq565-uart-refusal-ports-fsm-output-map) (:e fq565-uart-refusal-spec))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-a-reset-rooted-uart-refusal-is-determined-by-the-sampled-pin-history
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 reset))
         (at (+ start (* 2 n)))
         (next (+ 2 at))
         (mode (fq565-uart-receive-mode-at at outs))
         (modeled (fq565-uart-receive-and-parse
                   (fq468-uart-rx-input-window n start envs)
                   (fq565-uart-receive-mode-window n start outs)
                   '(0 0 0 0 0 0 1 1) '(0 0 0 0 0)))
         (refusal (fq565-uart-decoded-refusal-kind modeled)))
    (implies (and (natp n) (natp reset)
                  (fq468-uart-rx-samples-with-reset 0 reset envs outs)
                  (fq468-uart-request-prefix-sampled-clock 0 reset envs outs)
                  (fq565-uart-parser-pad-window n start envs outs)
                  (fq565-uart-parser-pad-clock at envs outs)
                  (fq468-clock (fq565-uart-refusal-ports-fsm-constraints) at envs outs)
                  (fq565-uart-decoded-final-byte-p modeled))
             (and (implies (and (equal (first mode) 0) refusal)
                           (and (fq565-uart-no-command-offer-at next outs)
                                (equal (fq565-uart-refusal-pin 'next-tx-valid next outs) 1)
                                (equal (fq565-uart-refusal-pin 'next-kind next outs) refusal)
                                (equal (fq565-uart-refusal-pin 'next-response-token next outs) 0)
                                (equal (fq565-uart-refusal-pin 'next-response-index next outs) 0)))
                  (implies (and (equal mode '(2 0 0)) (not (fq565-uart-decoded-clear-p modeled)))
                           (and (fq565-uart-no-command-offer-at next outs)
                                (equal (fq565-uart-refusal-pin 'next-tx-valid next outs) 0)
                                (equal (fq565-uart-refusal-pin 'next-pending next outs) 0)
                                (equal (fq565-uart-refusal-pin 'next-phase next outs) 2))))))
  :hints (("Goal"
           :use (fq565-g50-board-reset-derives-the-uart-prefix-from-its-sampled-pad-bits
                 (:instance fq565-g50-a-decoded-request-with-defined-fields-determines-its-refusal-effects
                   (k (+ (+ 2 reset) (* 2 n)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
