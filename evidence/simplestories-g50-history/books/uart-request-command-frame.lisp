(in-package "SV")

(include-book "uart-request-byte-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-clear-frame-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-step-frame-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-request-final-byte-clock (opcode gaps wait k)
  (+ (fq468-uart-request-byte-prefix-end (list 165 opcode 0 0) gaps k) (* 2 wait)))

(defund fq468-uart-request-five-byte-contacts (opcode gaps wait k envs outs)
  (let* ((bytes (list 165 opcode 0 0))
         (start-wait (fq468-uart-request-byte-prefix-end bytes gaps k))
         (final (fq468-uart-request-final-byte-clock opcode gaps wait k)))
    (and (natp k) (natp start-wait) (natp wait)
         (equal (car (fq468-uart-request-prefix-at k outs)) 0)
         (fq468-uart-request-byte-prefix-clocks bytes gaps k envs outs)
         (fq468-uart-request-gap-clocks wait start-wait envs outs)
         (fq468-uart-request-accepts-byte-clock (fq468-uart-request-crc opcode 0 0) final envs outs))))

(defthm fq468-g50-the-fifth-request-byte-checks-the-crc-from-the-four-accepted-prefix-bytes
  (let* ((outs (fq468-outputs envs initst))
         (final (fq468-uart-request-final-byte-clock opcode gaps wait k))
         (crc (fq468-uart-request-crc opcode 0 0)))
    (implies (fq468-uart-request-five-byte-contacts opcode gaps wait k envs outs)
             (and (equal (fq468-uart-request-prefix-at final outs) (list 4 crc opcode 0 0))
                  (fq468-uart-request-accepts-byte-clock crc final envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-the-four-request-bytes-install-the-opcode-payload-and-reference-crc
                   (low 0) (high 0))
                 (:instance fq468-g50-the-uart-request-prefix-survives-arbitrary-qualified-gaps-between-bytes
                   (n wait) (k (fq468-uart-request-byte-prefix-end (list 165 opcode 0 0) gaps k))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-uart-request-five-byte-contacts fq468-uart-request-final-byte-clock))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-uart-request-step-probes-observe-the-same-received-fields
   (and (equal (fq468-uart-step-frame-pin 'phase-seen k outs) (fq468-uart-request-prefix-pin 'phase-seen k outs))
        (equal (fq468-uart-step-frame-pin 'valid-seen k outs) (fq468-uart-request-prefix-pin 'valid-seen k outs))
        (equal (fq468-uart-step-frame-pin 'byte-seen k outs) (fq468-uart-request-prefix-pin 'byte-seen k outs))
        (equal (fq468-uart-step-frame-pin 'index-seen k outs) (fq468-uart-request-prefix-pin 'index-seen k outs))
        (equal (fq468-uart-step-frame-pin 'crc-seen k outs) (fq468-uart-request-prefix-pin 'crc-seen k outs))
        (equal (fq468-uart-step-frame-pin 'opcode-seen k outs) (fq468-uart-request-prefix-pin 'opcode-seen k outs))
        (equal (fq468-uart-step-frame-pin 'token-low-seen k outs) (fq468-uart-request-prefix-pin 'low-seen k outs))
        (equal (fq468-uart-step-frame-pin 'token-high-seen k outs) (fq468-uart-request-prefix-pin 'high-seen k outs)))
   :hints (("Goal" :in-theory (e/d (fq468-uart-step-frame-pin fq468-uart-request-prefix-pin fq468-projection-tile-pin
                                    (:e fq468-uart-step-frame-ports-fsm-output-map)
                                    (:e fq468-uart-request-prefix-ports-fsm-output-map))
                                   (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(local
 (defthm fq468-uart-request-clear-probes-observe-the-same-received-fields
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
   :hints (("Goal" :in-theory (e/d (fq468-uart-clear-frame-pin fq468-uart-request-prefix-pin fq468-projection-tile-pin
                                    (:e fq468-uart-clear-frame-ports-fsm-output-map)
                                    (:e fq468-uart-request-prefix-ports-fsm-output-map))
                                   (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(defthm fq468-g50-an-assembled-step-request-qualifies-the-physical-step-frame-clock
  (let* ((outs (fq468-outputs envs initst))
         (final (fq468-uart-request-final-byte-clock 1 gaps wait k)))
    (implies (and (fq468-uart-request-five-byte-contacts 1 gaps wait k envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen final outs) 0)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) final envs outs)
                  (equal (fq468-uart-step-frame-pin 'unknown-seen final outs) 0)
                  (unsigned-byte-p 1 (fq468-uart-step-frame-pin 'active-seen (+ 2 final) outs)))
             (fq468-uart-crc-valid-step-frame-clock final envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-the-fifth-request-byte-checks-the-crc-from-the-four-accepted-prefix-bytes (opcode 1))
                 (:instance fq468-uart-request-step-probes-observe-the-same-received-fields
                   (k (fq468-uart-request-final-byte-clock 1 gaps wait k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-request-accepts-byte-clock fq468-uart-request-prefix-live-clock
                            fq468-uart-request-prefix-sampled-clock fq468-uart-request-prefix-at fq468-uart-crc-valid-step-frame-clock)
                           ((tau-system) fq468-outputs fq468-clock lhs-eval-zx nth unsigned-byte-p
                            fq468-uart-step-frame-pin fq468-uart-request-prefix-pin fq468-uart-request-crc))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-an-assembled-clear-request-qualifies-the-physical-clear-frame-clock
  (let* ((outs (fq468-outputs envs initst))
         (final (fq468-uart-request-final-byte-clock 2 gaps wait k)))
    (implies (and (fq468-uart-request-five-byte-contacts 2 gaps wait k envs outs)
                  (fq468-clock (fq468-uart-clear-frame-ports-fsm-constraints) final envs outs)
                  (equal (fq468-uart-clear-frame-pin 'unknown-seen final outs) 0))
             (fq468-uart-crc-valid-clear-frame-clock final envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-the-fifth-request-byte-checks-the-crc-from-the-four-accepted-prefix-bytes (opcode 2))
                 (:instance fq468-uart-request-clear-probes-observe-the-same-received-fields
                   (k (fq468-uart-request-final-byte-clock 2 gaps wait k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-request-accepts-byte-clock fq468-uart-request-prefix-live-clock
                            fq468-uart-request-prefix-sampled-clock fq468-uart-request-prefix-at fq468-uart-crc-valid-clear-frame-clock)
                           ((tau-system) fq468-outputs fq468-clock lhs-eval-zx nth unsigned-byte-p
                            fq468-uart-clear-frame-pin fq468-uart-request-prefix-pin fq468-uart-request-crc))
           :do-not-induct t))
  :rule-classes nil)
