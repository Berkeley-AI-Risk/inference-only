(in-package "SV")

(include-book "service-uart-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-reachability-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq684-uart-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq684-uart-ports-fsm-output-map))) (nth k outs)))

(defun fq684-uart-read-fields (fields)
  (if (endp fields) nil
    (cons (list 'fq684-uart-pin (list 'quote (nth 3 (car fields))) 'k 'outs)
          (fq684-uart-read-fields (cdr fields)))))

(defmacro fq684-uart-read-events ()
  `(progn
     (defund fq684-uart-at (k outs)
       (fq684-uart-reg-list ,(fq684-uart-read-fields *fq684-uart-registers*)))
     (defund fq684-uart-service-at (k outs)
       (list ,@(fq684-uart-read-fields *fq684-uart-service*)))))

(fq684-uart-read-events)

(defund fq684-uart-model-service (pins u)
  (b* (((list active failed append-ready step-ready phase locked fail child generated) pins))
    (fq684-uart-service active failed append-ready step-ready phase locked fail child generated (second u))))

(defund fq684-uart-observed-at (k outs)
  (list (fq684-uart-pin 'append-take k outs)
        (fq684-uart-pin 'step-take k outs)
        (fq684-uart-pin 'token-take k outs)
        (fq684-uart-pin 'clear-seen k outs)
        (fq684-uart-pin 'append-token k outs)
        (fq684-uart-pin 'append-valid k outs)
        (fq684-uart-pin 'step-valid k outs)
        (fq684-uart-pin 'pad k outs)
        (if (equal (fq684-uart-pin 'result-ready k outs) 1)
            (fq684-uart-pin 'result-valid k outs) 0)))

(defund fq684-uart-pending-p (k outs)
  (equal (fq684-uart-pin 'phase-seen k outs) 2))

(defund fq684-uart-step-accepted-p (k outs)
  (and (equal (fq684-uart-pin 'step-take k outs) 1)
       (equal (fq684-uart-pin 'failed-seen k outs) 0)))

(defund fq684-uart-capture-p (k outs)
  (and (equal (fq684-uart-pin 'result-ready k outs) 1)
       (equal (fq684-uart-pin 'result-valid k outs) 1)))

(defund fq684-uart-reset-p (k envs outs)
  (and (fq468-clock (fq684-uart-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 0)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 0)
       (unsigned-byte-p 1 (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)))))

(defund fq684-uart-clock-p (k envs outs)
  (and (fq468-clock (fq684-uart-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 1)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)
       (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
       (unsigned-byte-p 1 (fq684-uart-pin 'active-seen k outs))
       (unsigned-byte-p 1 (fq684-uart-pin 'failed-seen k outs))
       (unsigned-byte-p 1 (fq684-uart-pin 'append-ready-seen k outs))
       (unsigned-byte-p 1 (fq684-uart-pin 'step-ready-seen k outs))
       (unsigned-byte-p 5 (fq684-uart-pin 'shell-state-seen k outs))
       (unsigned-byte-p 1 (fq684-uart-pin 'locked-seen k outs))
       (unsigned-byte-p 1 (fq684-uart-pin 'shell-fail-seen k outs))
       (unsigned-byte-p 1 (fq684-uart-pin 'child-seen k outs))
       (unsigned-byte-p 12 (fq684-uart-pin 'generated-seen k outs))))

(defun fq684-uart-window (n k envs outs)
  (if (zp n) t
    (and (fq684-uart-clock-p k envs outs)
         (fq684-uart-window (1- n) (+ 2 k) envs outs))))

; The selected clock is qualified separately from the prior n clocks.
(defund fq684-uart-history-p (reset n k envs outs)
  (and (natp reset) (natp n) (equal k (+ 2 reset (* 2 n)))
       (fq684-uart-reset-p reset envs outs)
       (fq684-uart-window n (+ 2 reset) envs outs)
       (fq684-uart-clock-p k envs outs)))

(defthm fq684-uart-shell-observers-agree
  (and (equal (fq684-uart-pin 'step-take k outs) (fq676-pin 'step-take k outs))
       (equal (fq684-uart-pin 'token-take k outs) (fq676-pin 'token-take-seen k outs))
       (equal (fq684-uart-pin 'clear-seen k outs) (fq676-pin 'clear-low-seen k outs))
       (equal (fq684-uart-pin 'append-valid k outs) (fq676-pin 'append-valid-seen k outs))
       (equal (fq684-uart-pin 'step-valid k outs) (fq676-pin 'step-valid-seen k outs))
       (equal (fq684-uart-pin 'append-take k outs) (fq468-shell-prefix-pin 'append-take k outs))
       (equal (fq684-uart-pin 'append-token k outs) (fq468-shell-prefix-pin 'token-seen k outs)))
  :hints (("Goal" :in-theory
           (e/d (fq684-uart-pin fq676-pin fq468-shell-prefix-pin
                 (:e fq684-uart-ports-fsm-output-map) (:e fq676-step-ports-fsm-output-map)
                 (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil)

(local
 (defthm fq684-uart-current-widths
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

(defthm fq684-uart-reset-state
  (let* ((outs (fq468-outputs envs initst))
         (after (fq684-uart-at (+ 2 k) outs)))
    (implies (fq684-uart-reset-p k envs outs)
             (and (equal after *fq684-uart-initial*) (fq684-uart-state-p after))))
  :hints (("Goal"
           :use ((:instance fq684-uart-g50-reset
                  (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq684-uart-reset-p fq684-uart-at fq684-uart-pin
                            fq468-clock fq468-outputs (:e fq684-uart-state-p)
                            (:e fq684-uart-ports-fsm-output-map) (:e fq684-uart-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-uart-live-step
  (let* ((outs (fq468-outputs envs initst))
         (u (fq684-uart-at k outs))
         (service (fq684-uart-model-service (fq684-uart-service-at k outs) u))
         (after (fq684-uart-at (+ 2 k) outs)))
    (implies (and (fq684-uart-clock-p k envs outs)
                  (fq684-uart-state-p u))
             (and (equal after (fq684-uart-next (fq468-uart-rx-pad-input k envs) service u))
                  (fq684-uart-state-p after)
                  (equal (fq684-uart-observed-at k outs) (fq684-uart-observation service u)))))
  :hints (("Goal"
           :use ((:instance fq684-uart-current-widths (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-g50-live
                  (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq684-uart-clock-p fq684-uart-at fq684-uart-pin
                            fq684-uart-model-service fq684-uart-service-at fq684-uart-observed-at
                            fq468-uart-rx-pad-input fq468-clock fq468-outputs
                            (:e fq684-uart-ports-fsm-output-map) (:e fq684-uart-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
