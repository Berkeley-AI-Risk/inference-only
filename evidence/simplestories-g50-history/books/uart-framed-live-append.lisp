(in-package "SV")

(include-book "uart-framed-command-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthm fq468-g50-a-physical-append-in-a-live-epoch-qualifies-the-indexed-tape-write
  (let* ((outs (fq468-outputs envs initst))
         (frame (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior))
         (offer (+ 2 frame))
         (count (fq468-shell-prefix-pin 'tape-seen offer outs)))
    (implies (and (fq468-uart-framed-parser-input
                   (fq468-uart-framed-command-bytes 0 low high) idle-clocks previous prior envs outs)
                  (equal (car (fq468-uart-request-prefix-at (+ 2 prior) outs)) 0)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) frame envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen frame outs) 0)
                  (unsigned-byte-p 8 low) (unsigned-byte-p 4 high) (< (logapp 8 low high) 4019)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (and (equal (fq468-shell-prefix-pin 'append-take offer outs) 1)
                  (equal (fq468-shell-prefix-pin 'step-take offer outs) 0)
                  (fq468-tape-indexed-append-clock offer envs outs)
                  (equal (fq468-tape-pin 'count-seen offer outs) count)
                  (equal (fq468-tape-pin 'token-seen offer outs) (logapp 8 low high))
                  (equal (fq468-tape-watched-word count (+ 2 offer) outs) (logapp 8 low high)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-a-physical-request-has-the-modeled-fields-and-crc-at-its-final-byte
                   (opcode 0))
                 (:instance fq468-g50-the-checked-append-request-qualifies-the-exact-shell-command-clock
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior)))
                 (:instance fq468-g50-uart-append-is-admitted-at-the-actual-tape-count
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior)))
                 (:instance fq468-g50-uart-append-installs-its-exact-payload-in-the-physical-tape
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-uart-checked-request-at (:executable-counterpart unsigned-byte-p)))
           :do-not-induct t))
  :rule-classes nil)
