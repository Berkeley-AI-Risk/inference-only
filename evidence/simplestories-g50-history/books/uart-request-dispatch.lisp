(in-package "SV")

(include-book "uart-request-known-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-append-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-checked-request-at (opcode low high k envs outs)
  (let ((crc (fq468-uart-request-crc opcode low high)))
    (and (equal (fq468-uart-request-prefix-at k outs) (list 4 crc opcode low high))
         (fq468-uart-request-accepts-byte-clock crc k envs outs))))

(local
 (defthm fq468-uart-ordinary-command-and-parser-read-the-same-physical-fields
   (and (equal (fq468-uart-step-frame-pin 'phase-seen k outs) (fq468-uart-request-prefix-pin 'phase-seen k outs))
        (equal (fq468-uart-step-frame-pin 'valid-seen k outs) (fq468-uart-request-prefix-pin 'valid-seen k outs))
        (equal (fq468-uart-step-frame-pin 'byte-seen k outs) (fq468-uart-request-prefix-pin 'byte-seen k outs))
        (equal (fq468-uart-step-frame-pin 'index-seen k outs) (fq468-uart-request-prefix-pin 'index-seen k outs))
        (equal (fq468-uart-step-frame-pin 'crc-seen k outs) (fq468-uart-request-prefix-pin 'crc-seen k outs))
        (equal (fq468-uart-step-frame-pin 'opcode-seen k outs) (fq468-uart-request-prefix-pin 'opcode-seen k outs))
        (equal (fq468-uart-step-frame-pin 'token-low-seen k outs) (fq468-uart-request-prefix-pin 'low-seen k outs))
        (equal (fq468-uart-step-frame-pin 'token-high-seen k outs) (fq468-uart-request-prefix-pin 'high-seen k outs)))
   :hints (("Goal" :in-theory (e/d (fq468-uart-step-frame-pin fq468-uart-request-prefix-pin
                                    fq468-projection-tile-pin (:e fq468-uart-step-frame-ports-fsm-output-map)
                                    (:e fq468-uart-request-prefix-ports-fsm-output-map))
                                   (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(local
 (defthm fq468-uart-clear-command-and-parser-read-the-same-physical-fields
   (and (equal (fq468-uart-clear-frame-pin 'phase-seen k outs) (fq468-uart-request-prefix-pin 'phase-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'pending-seen k outs) (fq468-uart-request-prefix-pin 'pending-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'result-seen k outs) (fq468-uart-request-prefix-pin 'result-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'valid-seen k outs) (fq468-uart-request-prefix-pin 'valid-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'byte-seen k outs) (fq468-uart-request-prefix-pin 'byte-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'index-seen k outs) (fq468-uart-request-prefix-pin 'index-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'crc-seen k outs) (fq468-uart-request-prefix-pin 'crc-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'opcode-seen k outs) (fq468-uart-request-prefix-pin 'opcode-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'token-low-seen k outs) (fq468-uart-request-prefix-pin 'low-seen k outs))
        (equal (fq468-uart-clear-frame-pin 'token-high-seen k outs) (fq468-uart-request-prefix-pin 'high-seen k outs)))
   :hints (("Goal" :in-theory (e/d (fq468-uart-clear-frame-pin fq468-uart-request-prefix-pin
                                    fq468-projection-tile-pin (:e fq468-uart-clear-frame-ports-fsm-output-map)
                                    (:e fq468-uart-request-prefix-ports-fsm-output-map))
                                   (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(local
 (defthm fq468-uart-live-ordinary-request-has-no-unknown-data
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) k envs outs)
                   (fq468-uart-request-prefix-live-clock k envs outs))
              (equal (fq468-uart-step-frame-pin 'unknown-seen k outs) 0)))
   :hints (("Goal"
            :use ((:instance fq468-g50-defined-uart-fields-deassert-request-unknown-at-step-or-append
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-uart-ordinary-command-and-parser-read-the-same-physical-fields
                    (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-uart-request-prefix-live-clock fq468-uart-request-prefix-sampled-clock
                             fq468-clock fq468-outputs fq468-uart-step-frame-pin
                             (:e fq468-uart-step-frame-ports-fsm-output-map) (:e fq468-uart-step-frame-spec)
                             unsigned-byte-p integer-range-p)
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take fq468-uart-request-prefix-pin
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-uart-live-clear-request-has-no-unknown-data
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-clock (fq468-uart-clear-frame-ports-fsm-constraints) k envs outs)
                   (fq468-uart-request-prefix-live-clock k envs outs))
              (equal (fq468-uart-clear-frame-pin 'unknown-seen k outs) 0)))
   :hints (("Goal"
            :use ((:instance fq468-g50-defined-uart-fields-deassert-request-unknown-at-clear
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-uart-clear-command-and-parser-read-the-same-physical-fields
                    (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-uart-request-prefix-live-clock fq468-uart-request-prefix-sampled-clock
                             fq468-clock fq468-outputs fq468-uart-clear-frame-pin
                             (:e fq468-uart-clear-frame-ports-fsm-output-map) (:e fq468-uart-clear-frame-spec)
                             unsigned-byte-p integer-range-p)
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take fq468-uart-request-prefix-pin
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-the-checked-append-request-qualifies-the-exact-shell-command-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-uart-checked-request-at 0 low high k envs outs)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) k envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen k outs) 0)
                  (unsigned-byte-p 8 low) (unsigned-byte-p 4 high) (< (logapp 8 low high) 4019)
                  (unsigned-byte-p 1 (fq468-uart-step-frame-pin 'active-seen (+ 2 k) outs)))
             (fq468-uart-crc-valid-append-frame-clock k low high envs outs)))
  :hints (("Goal"
           :use (fq468-uart-live-ordinary-request-has-no-unknown-data
                 (:instance fq468-uart-ordinary-command-and-parser-read-the-same-physical-fields
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-checked-request-at fq468-uart-request-prefix-at
                            fq468-uart-request-accepts-byte-clock fq468-uart-request-prefix-live-clock
                            fq468-uart-request-prefix-sampled-clock fq468-uart-crc-valid-append-frame-clock)
                           ((tau-system) fq468-outputs fq468-clock lhs-eval-zx nth unsigned-byte-p logapp
                            fq468-uart-step-frame-pin fq468-uart-request-prefix-pin fq468-uart-request-crc))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-the-checked-step-request-qualifies-the-physical-dispatch-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-uart-checked-request-at 1 0 0 k envs outs)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) k envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen k outs) 0)
                  (unsigned-byte-p 1 (fq468-uart-step-frame-pin 'active-seen (+ 2 k) outs)))
             (fq468-uart-crc-valid-step-frame-clock k envs outs)))
  :hints (("Goal"
           :use (fq468-uart-live-ordinary-request-has-no-unknown-data
                 (:instance fq468-uart-ordinary-command-and-parser-read-the-same-physical-fields
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-checked-request-at fq468-uart-request-prefix-at
                            fq468-uart-request-accepts-byte-clock fq468-uart-request-prefix-live-clock
                            fq468-uart-request-prefix-sampled-clock fq468-uart-crc-valid-step-frame-clock)
                           ((tau-system) fq468-outputs fq468-clock lhs-eval-zx nth unsigned-byte-p
                            fq468-uart-step-frame-pin fq468-uart-request-prefix-pin fq468-uart-request-crc))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-the-checked-clear-request-qualifies-the-physical-dispatch-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-uart-checked-request-at 2 0 0 k envs outs)
                  (fq468-clock (fq468-uart-clear-frame-ports-fsm-constraints) k envs outs))
             (fq468-uart-crc-valid-clear-frame-clock k envs outs)))
  :hints (("Goal"
           :use (fq468-uart-live-clear-request-has-no-unknown-data
                 (:instance fq468-uart-clear-command-and-parser-read-the-same-physical-fields
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-checked-request-at fq468-uart-request-prefix-at
                            fq468-uart-request-accepts-byte-clock fq468-uart-request-prefix-live-clock
                            fq468-uart-request-prefix-sampled-clock fq468-uart-crc-valid-clear-frame-clock)
                           ((tau-system) fq468-outputs fq468-clock lhs-eval-zx nth unsigned-byte-p
                            fq468-uart-clear-frame-pin fq468-uart-request-prefix-pin fq468-uart-request-crc))
           :do-not-induct t))
  :rule-classes nil)
