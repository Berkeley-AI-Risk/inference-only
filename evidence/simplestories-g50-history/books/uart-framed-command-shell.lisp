(in-package "SV")

(include-book "uart-framed-command-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-request-dispatch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-append-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthm fq468-g50-a-physical-append-from-reset-installs-its-exact-token-in-the-tape
  (let* ((outs (fq468-outputs envs initst))
         (frame (fq468-uart-framed-command-crc-clock 0 low high idle-clocks (+ 2 reset)))
         (offer (+ 2 frame))
         (count (fq468-shell-prefix-pin 'tape-seen offer outs)))
    (implies (and (fq468-uart-framed-command-from-release 0 low high idle-clocks reset envs outs)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) frame envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen frame outs) 0)
                  (unsigned-byte-p 8 low) (unsigned-byte-p 4 high) (< (logapp 8 low high) 4019)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (and (equal (fq468-shell-prefix-pin 'append-take offer outs) 1)
                  (equal (fq468-shell-prefix-pin 'step-take offer outs) 0)
                  (equal (fq468-tape-watched-word count (+ 2 offer) outs) (logapp 8 low high)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-a-physical-request-from-reset-has-the-modeled-fields-and-crc-at-its-final-byte
                   (opcode 0))
                 (:instance fq468-g50-the-checked-append-request-qualifies-the-exact-shell-command-clock
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks (+ 2 reset))))
                 (:instance fq468-g50-uart-append-is-admitted-at-the-actual-tape-count
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks (+ 2 reset))))
                 (:instance fq468-g50-uart-append-installs-its-exact-payload-in-the-physical-tape
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks (+ 2 reset)))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-uart-checked-request-at (:executable-counterpart unsigned-byte-p)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-a-physical-step-request-qualifies-shell-replay-at-the-crc-clock
  (let* ((outs (fq468-outputs envs initst))
         (frame (fq468-uart-framed-command-crc-clock 1 0 0 idle-clocks prior))
         (offer (+ 2 frame)))
    (implies (and (fq468-uart-framed-parser-input
                   (fq468-uart-framed-command-bytes 1 0 0) idle-clocks previous prior envs outs)
                  (equal (car (fq468-uart-request-prefix-at (+ 2 prior) outs)) 0)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) frame envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen frame outs) 0)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-step-replay-contacts offer envs outs))
             (and (fq468-uart-crc-valid-step-frame-clock frame envs outs)
                  (fq468-shell-prefix-replay-step-clock offer envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-a-physical-request-has-the-modeled-fields-and-crc-at-its-final-byte
                   (opcode 1) (low 0) (high 0))
                 (:instance fq468-g50-the-checked-step-request-qualifies-the-physical-dispatch-clock
                   (k (fq468-uart-framed-command-crc-clock 1 0 0 idle-clocks prior)))
                 (:instance fq468-g50-uart-step-frame-qualifies-the-shell-replay-clock
                   (k (fq468-uart-framed-command-crc-clock 1 0 0 idle-clocks prior))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-uart-checked-request-at (:executable-counterpart unsigned-byte-p)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-a-physical-clear-request-asserts-the-board-guard-and-ddr-clear
  (let* ((outs (fq468-outputs envs initst))
         (frame (fq468-uart-framed-command-crc-clock 2 0 0 idle-clocks prior))
         (pulse (+ 2 frame)))
    (implies (and (fq468-uart-framed-parser-input
                   (fq468-uart-framed-command-bytes 2 0 0) idle-clocks previous prior envs outs)
                  (equal (car (fq468-uart-request-prefix-at (+ 2 prior) outs)) 0)
                  (fq468-clock (fq468-uart-clear-frame-ports-fsm-constraints) frame envs outs))
             (and (fq468-uart-crc-valid-clear-frame-clock frame envs outs)
                  (equal (fq468-uart-clear-frame-pin 'next-clear pulse outs) 1)
                  (equal (fq468-uart-clear-frame-pin 'next-guard-clear pulse outs) 1)
                  (equal (fq468-uart-clear-frame-pin 'next-ddr-clear pulse outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-a-physical-request-has-the-modeled-fields-and-crc-at-its-final-byte
                   (opcode 2) (low 0) (high 0))
                 (:instance fq468-g50-the-checked-clear-request-qualifies-the-physical-dispatch-clock
                   (k (fq468-uart-framed-command-crc-clock 2 0 0 idle-clocks prior)))
                 (:instance fq468-g50-uart-clear-frame-asserts-the-guard-and-ddr-clear-on-the-next-sample
                   (k (fq468-uart-framed-command-crc-clock 2 0 0 idle-clocks prior))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq468-uart-checked-request-at))
           :do-not-induct t))
  :rule-classes nil)
