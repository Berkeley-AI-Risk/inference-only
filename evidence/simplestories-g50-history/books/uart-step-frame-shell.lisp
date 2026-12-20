(in-package "SV")

(include-book "uart-step-frame-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-prefix-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-step-frame-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-uart-step-frame-ports-fsm-output-map))) (nth k outs)))

(defund fq468-uart-crc-valid-step-frame-clock (k envs outs)
  (let ((byte (fq468-uart-step-frame-pin 'byte-seen k outs)))
    (and (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 1)
         (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)
         (equal (fq468-uart-step-frame-pin 'phase-seen k outs) 0)
         (equal (fq468-uart-step-frame-pin 'valid-seen k outs) 1)
         (equal (fq468-uart-step-frame-pin 'index-seen k outs) 4)
         (equal (fq468-uart-step-frame-pin 'unknown-seen k outs) 0)
         (unsigned-byte-p 8 byte)
         (equal byte (fq468-uart-step-frame-pin 'crc-seen k outs))
         (equal (fq468-uart-step-frame-pin 'opcode-seen k outs) 1)
         (equal (fq468-uart-step-frame-pin 'token-low-seen k outs) 0)
         (equal (fq468-uart-step-frame-pin 'token-high-seen k outs) 0)
         (unsigned-byte-p 1 (fq468-uart-step-frame-pin 'active-seen (+ 2 k) outs)))))

(local
 (defthm fq468-uart-step-and-replay-probe-the-same-shell-offers
   (and (equal (fq468-uart-step-frame-pin 'shell-token k outs) (fq468-shell-prefix-pin 'token-seen k outs))
        (equal (fq468-uart-step-frame-pin 'shell-append k outs) (fq468-shell-prefix-pin 'append-seen k outs))
        (equal (fq468-uart-step-frame-pin 'shell-step k outs) (fq468-shell-prefix-pin 'step-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-uart-step-frame-pin fq468-shell-prefix-pin
                             (:e fq468-uart-step-frame-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(defthm fq468-g50-uart-step-frame-selects-the-shell-offer-on-the-next-sample
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k)))
    (implies (fq468-uart-crc-valid-step-frame-clock k envs outs)
             (and (equal (fq468-uart-step-frame-pin 'next-phase offer outs) 1)
                  (equal (fq468-uart-step-frame-pin 'next-command offer outs) 1)
                  (equal (fq468-shell-prefix-pin 'token-seen offer outs) 0)
                  (equal (fq468-shell-prefix-pin 'append-seen offer outs) 0)
                  (equal (fq468-shell-prefix-pin 'step-seen offer outs)
                         (fq468-uart-step-frame-pin 'active-seen offer outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-crc-valid-uart-step-drives-the-physical-shell-offer
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-uart-step-and-replay-probe-the-same-shell-offers
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-crc-valid-step-frame-clock fq468-uart-step-frame-pin fq468-clock fq468-outputs
                            (:e fq468-uart-step-frame-ports-fsm-output-map) (:e fq468-uart-step-frame-spec)
                            unsigned-byte-p integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            fq468-shell-prefix-pin lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-uart-step-replay-contacts (k envs outs)
  (let ((tape (fq468-shell-prefix-pin 'tape-seen k outs))
        (committed (fq468-shell-prefix-pin 'committed-seen k outs))
        (prefixes (fq468-shell-prefix-pin 'prefixes-seen k outs)))
    (and (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-shell-prefix-pin 'reset-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'clear-rise-seen (+ 1 k) outs) 0)
         (equal (fq468-shell-prefix-pin 'phase-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'owner-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'locked-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'fail-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'upstream-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'child-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'lock-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'watchdog-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'private-fault-seen k outs) 0)
         (unsigned-byte-p 12 tape) (unsigned-byte-p 12 committed)
         (< committed tape) (<= tape 2048)
         (unsigned-byte-p 1 (fq468-shell-prefix-pin 'hidden-seen k outs))
         (unsigned-byte-p 12 (fq468-shell-prefix-pin 'position-seen k outs))
         (unsigned-byte-p 72 prefixes) (fq468-terminal-prefixes-match 6 prefixes committed))))

(defthm fq468-g50-uart-step-frame-qualifies-the-shell-replay-clock
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k)))
    (implies (and (fq468-uart-crc-valid-step-frame-clock k envs outs)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-step-replay-contacts offer envs outs))
             (fq468-shell-prefix-replay-step-clock offer envs outs)))
  :hints (("Goal"
           :use fq468-g50-uart-step-frame-selects-the-shell-offer-on-the-next-sample
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-uart-step-replay-contacts fq468-shell-prefix-replay-step-clock
                           (:executable-counterpart unsigned-byte-p) (:executable-counterpart <)))
           :do-not-induct t))
  :rule-classes nil)
