(in-package "SV")

(include-book "service-uart-rx" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Logical suffix still to launch. In slot zero CRC capture is pending.
; Later slots use the actual stored CRC. The running byte is separate.
(defund fq684-uart-queue (phase index kind payload crc)
  (let ((lo (loghead 8 payload)) (hi (logtail 8 payload)))
    (if (and (equal phase 3) (equal kind 129))
        (case index
          (0 (list 5 90 129 lo hi (fq468-uart-token-crc payload)))
          (1 (list 4 129 lo hi crc 0))
          (2 (list 3 lo hi crc 0 0))
          (3 (list 2 hi crc 0 0 0))
          (4 (list 1 crc 0 0 0 0))
          (otherwise '(0 0 0 0 0 0)))
      '(0 0 0 0 0 0))))

(defund fq684-uart-pop (q)
  (list (1- (car q)) (nth 2 q) (nth 3 q) (nth 4 q) (nth 5 q) 0))

(defund fq684-uart-remaining (tx)
  (if (equal (car tx) 1)
      (+ 1 (nth 2 tx) (* 217 (- 9 (nth 1 tx))))
    0))

; A STEP is accepted by the protocol only through the outer ready gate.
; CLEAR wins when already queued. A new CLEAR byte arriving on the same
; clock as a result is ignored by the receiver-side request parser.
(defund fq684-uart-events (phase clear active failed step-take token-take
                           result-ready result-valid generated pad queue tx
                           next-phase next-queue next-tx)
  (let ((capture (and (equal result-ready 1) (equal result-valid 1))))
    (and (iff capture (and (equal token-take 1) (equal failed 0)))
         (iff (equal next-phase 2)
              (or (and (equal step-take 1) (equal failed 0))
                  (and (equal phase 2) (equal clear 0) (not capture))))
         (implies (equal token-take 1)
                  (and (equal phase 2) (equal clear 0) (equal active 1)))
         (implies capture
                  (and (equal next-phase 3)
                       (equal next-queue (cons 5 (fq468-uart-step-frame generated)))
                       (equal (car next-tx) 0)))
         (implies (and (< 0 (car queue)) (equal (car tx) 0))
                  (and (equal pad 1)
                       (unsigned-byte-p 8 (cadr queue))
                       (equal next-tx (fq468-uart-tx-launched (cadr queue)))
                       (equal next-queue (fq684-uart-pop queue))))
         (implies (equal (car tx) 1)
                  (and (equal next-queue queue)
                       (equal pad (fq468-uart-tx-pad tx))
                       (equal next-tx (fq468-uart-tx-advance tx)))))))

(defmacro fq684-uart-classify ()
  (let ((vars (strip-cadrs *fq684-uart-registers*))
        (pins (strip-cadrs *fq684-uart-service*)))
    `(progn
       (make-event
        '(def-svtv-generalized-thm fq684-uart-events-algebra
           :svtv fq684-uart-ports :svtv-spec fq684-uart-spec
           :input-vars (serial) :spec-override-vars () :override-vars ,(append vars pins)
           :input-var-bindings ((board-low 1) (board-rise 1) (board-after 1))
           :unsigned-byte-hyps t
           :output-vars (step-take token-take result-ready result-valid pad
                         next-phase next-index next-kind next-payload next-crc
                         next-busy next-ordinal next-timer next-shift)
           :hyp (fq684-uart-state-p (fq684-uart-reg-list ,vars))
           :concl (fq684-uart-events
                   phase clear active failed step-take token-take result-ready result-valid
                   generated pad (fq684-uart-queue phase index kind payload crc)
                   (list busy ordinal timer shift)
                   next-phase (fq684-uart-queue next-phase next-index next-kind next-payload next-crc)
                   (list next-busy next-ordinal next-timer next-shift))
           :lemma-args (:rule-classes nil) :rule-classes nil))
       (make-event
        '(def-svtv-to-fsm-thm fq684-uart-g50-events
           :svtv-spec-thmname fq684-uart-events-algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites
         fq684-uart-state-p fq684-uart-queue fq684-uart-pop fq684-uart-events
         fq468-uart-step-frame fq468-uart-token-crc fq468-uart-crc-byte fq468-uart-crc-bits
         fq468-uart-tx-advance fq468-uart-tx-pad fq468-uart-tx-launched
         fq565-uart-with-command-token-defined-p fq565-uart-with-serializer-defined-p
         fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-defined-p
         fq565-uart-bridge-control-defined-p fq565-uart-transmit-control-defined-p
         fq468-uart-rx-defined-state))
 (fq684-uart-classify))

(local
 (defthm fq684-uart-event-widths
   (implies (fq684-uart-state-p (fq684-uart-at k outs))
            (and (unsigned-byte-p 2 (fq684-uart-pin 'rx-phase-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'rx-timer-seen k outs))
                 (unsigned-byte-p 3 (fq684-uart-pin 'rx-bit-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'rx-shift-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'rx-byte-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'rx-valid-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'rx-meta-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'rx-sync-seen k outs))
                 (unsigned-byte-p 3 (fq684-uart-pin 'ri-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'rc-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'op-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'lo-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'hi-seen k outs))
                 (unsigned-byte-p 3 (fq684-uart-pin 'phase-seen k outs))
                 (unsigned-byte-p 2 (fq684-uart-pin 'command-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'pending-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'recovery-seen k outs))
                 (unsigned-byte-p 3 (fq684-uart-pin 'index-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'busy-seen k outs))
                 (unsigned-byte-p 4 (fq684-uart-pin 'ordinal-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'timer-seen k outs))
                 (unsigned-byte-p 12 (fq684-uart-pin 'token-seen k outs))
                 (unsigned-byte-p 1 (fq684-uart-pin 'clear-q k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'kind-seen k outs))
                 (unsigned-byte-p 12 (fq684-uart-pin 'payload-seen k outs))
                 (unsigned-byte-p 8 (fq684-uart-pin 'crc-seen k outs))
                 (unsigned-byte-p 10 (fq684-uart-pin 'shift-seen k outs))))
   :hints (("Goal"
            :in-theory (e/d (fq684-uart-state-p fq684-uart-at
                             fq565-uart-with-command-token-defined-p fq565-uart-with-serializer-defined-p
                             fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-defined-p
                             fq565-uart-bridge-control-defined-p fq565-uart-transmit-control-defined-p
                             fq468-uart-rx-defined-state nth)
                            ((tau-system) unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defund fq684-uart-tx-at (k outs)
  (list (fq684-uart-pin 'busy-seen k outs) (fq684-uart-pin 'ordinal-seen k outs)
        (fq684-uart-pin 'timer-seen k outs) (fq684-uart-pin 'shift-seen k outs)))

(defund fq684-uart-queue-at (k outs)
  (fq684-uart-queue (fq684-uart-pin 'phase-seen k outs) (fq684-uart-pin 'index-seen k outs)
                    (fq684-uart-pin 'kind-seen k outs) (fq684-uart-pin 'payload-seen k outs)
                    (fq684-uart-pin 'crc-seen k outs)))

(defthm fq684-uart-physical-events
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq684-uart-clock-p k envs outs)
                  (fq684-uart-state-p (fq684-uart-at k outs)))
             (fq684-uart-events
              (fq684-uart-pin 'phase-seen k outs) (fq684-uart-pin 'clear-q k outs)
              (fq684-uart-pin 'active-seen k outs) (fq684-uart-pin 'failed-seen k outs)
              (fq684-uart-pin 'step-take k outs) (fq684-uart-pin 'token-take k outs)
              (fq684-uart-pin 'result-ready k outs) (fq684-uart-pin 'result-valid k outs)
              (fq684-uart-pin 'generated-seen k outs) (fq684-uart-pin 'pad k outs)
              (fq684-uart-queue-at k outs) (fq684-uart-tx-at k outs)
              (fq684-uart-pin 'phase-seen (+ 2 k) outs)
              (fq684-uart-queue-at (+ 2 k) outs) (fq684-uart-tx-at (+ 2 k) outs))))
  :hints (("Goal"
           :use ((:instance fq684-uart-event-widths (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-g50-events
                  (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq684-uart-clock-p fq684-uart-at fq684-uart-pin
                            fq684-uart-tx-at fq684-uart-queue-at fq468-uart-rx-pad-input
                            fq468-clock fq468-outputs
                            (:e fq684-uart-ports-fsm-output-map) (:e fq684-uart-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-uart-step-wait-and-result-capture
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq684-uart-history-p reset n k envs outs)
             (and (iff (fq684-uart-capture-p k outs)
                       (and (equal (fq684-uart-pin 'token-take k outs) 1)
                            (equal (fq684-uart-pin 'failed-seen k outs) 0)))
                  (iff (fq684-uart-pending-p (+ 2 k) outs)
                       (or (fq684-uart-step-accepted-p k outs)
                           (and (fq684-uart-pending-p k outs)
                                (equal (fq684-uart-pin 'clear-q k outs) 0)
                                (not (fq684-uart-capture-p k outs)))))
                  (implies (equal (fq684-uart-pin 'token-take k outs) 1)
                           (and (fq684-uart-pending-p k outs)
                                (equal (fq684-uart-pin 'clear-q k outs) 0)
                                (equal (fq684-uart-pin 'active-seen k outs) 1)))
                  (implies (fq684-uart-capture-p k outs)
                           (and (equal (fq684-uart-pin 'phase-seen (+ 2 k) outs) 3)
                                (equal (fq684-uart-queue-at (+ 2 k) outs)
                                       (cons 5 (fq468-uart-step-frame (fq684-uart-pin 'generated-seen k outs))))
                                (equal (car (fq684-uart-tx-at (+ 2 k) outs)) 0))))))
  :hints (("Goal"
           :use (fq684-uart-inputs-determine-every-command-and-serialized-bit
                 fq684-uart-physical-events)
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq684-uart-history-p fq684-uart-events fq684-uart-pending-p
                          fq684-uart-capture-p fq684-uart-step-accepted-p))
           :do-not-induct t))
  :rule-classes nil)
