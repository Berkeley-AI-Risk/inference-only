(in-package "SV")

(include-book "uart-clear-frame-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "guarded-clear-fanout-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-clear-prefix-release" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-clear-frame-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-uart-clear-frame-ports-fsm-output-map))) (nth k outs)))

(defund fq468-uart-crc-valid-clear-frame-clock (k envs outs)
  (let ((byte (fq468-uart-clear-frame-pin 'byte-seen k outs))
        (phase (fq468-uart-clear-frame-pin 'phase-seen k outs))
        (pending (fq468-uart-clear-frame-pin 'pending-seen k outs))
        (result (fq468-uart-clear-frame-pin 'result-seen k outs)))
    (and (fq468-clock (fq468-uart-clear-frame-ports-fsm-constraints) k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 1)
         (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)
         (equal (fq468-uart-clear-frame-pin 'valid-seen k outs) 1)
         (equal (fq468-uart-clear-frame-pin 'index-seen k outs) 4)
         (equal (fq468-uart-clear-frame-pin 'unknown-seen k outs) 0)
         (unsigned-byte-p 8 byte)
         (equal byte (fq468-uart-clear-frame-pin 'crc-seen k outs))
         (equal (fq468-uart-clear-frame-pin 'opcode-seen k outs) 2)
         (equal (fq468-uart-clear-frame-pin 'token-low-seen k outs) 0)
         (equal (fq468-uart-clear-frame-pin 'token-high-seen k outs) 0)
         (unsigned-byte-p 1 pending) (unsigned-byte-p 1 result)
         (or (equal phase 0) (and (equal phase 2) (equal pending 0) (equal result 0))))))

(defthm fq468-g50-uart-clear-frame-asserts-the-guard-and-ddr-clear-on-the-next-sample
  (let* ((outs (fq468-outputs envs initst))
         (pulse (+ 2 k)))
    (implies (fq468-uart-crc-valid-clear-frame-clock k envs outs)
             (and (equal (fq468-uart-clear-frame-pin 'next-clear pulse outs) 1)
                  (equal (fq468-uart-clear-frame-pin 'next-guard-clear pulse outs) 1)
                  (equal (fq468-uart-clear-frame-pin 'next-ddr-clear pulse outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-crc-valid-clear-byte-asserts-the-board-guard-and-ddr-clear
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-uart-crc-valid-clear-frame-clock fq468-uart-clear-frame-pin
                 (:e fq468-uart-clear-frame-ports-fsm-output-map) (:e fq468-uart-clear-frame-spec)
                 fq468-clock fq468-outputs unsigned-byte-p integer-range-p)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-uart-clear-shell-clock (k envs outs)
  (let ((phase (fq468-shell-prefix-pin 'phase-seen k outs))
        (locked (fq468-shell-prefix-pin 'locked-seen k outs))
        (committed (fq468-shell-prefix-pin 'committed-seen k outs))
        (prefixes (fq468-shell-prefix-pin 'prefixes-seen k outs)))
    (and (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-shell-prefix-pin 'reset-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-rise-seen (+ 1 k) outs)
                (fq468-shell-prefix-pin 'clear-low-seen k outs))
         (equal (fq468-shell-prefix-pin 'fail-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'upstream-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'child-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'lock-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'watchdog-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'private-fault-seen k outs) 0)
         (unsigned-byte-p 5 phase) (unsigned-byte-p 1 locked)
         (unsigned-byte-p 12 (fq468-shell-prefix-pin 'tape-seen k outs))
         (unsigned-byte-p 12 committed) (unsigned-byte-p 72 prefixes)
         (implies (and (equal phase 0) (equal locked 1))
                  (fq468-terminal-prefixes-match 6 prefixes committed)))))

(defund fq468-uart-clear-fanout-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-guarded-clear-fanout-ports-fsm-output-map))) (nth k outs)))

(defund fq468-uart-clear-pulse-clock (frame envs outs)
  (let ((pulse (+ 2 frame)))
    (and (natp frame)
         (fq468-uart-crc-valid-clear-frame-clock frame envs outs)
         (fq468-uart-clear-shell-clock pulse envs outs)
         (fq468-clock (fq468-guarded-clear-fanout-ports-fsm-constraints) pulse envs outs)
         (equal (fq468-uart-clear-fanout-pin 'active-seen pulse outs) 1))))

(local
 (defthm fq468-uart-clear-fanout-low-sample-has-no-overrides
   (implies (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
            (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                 (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
   :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
   :rule-classes nil))

(local
 (defthm fq468-asserted-guard-clear-on-an-active-clock-asserts-the-shell-clear
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-clock (fq468-guarded-clear-fanout-ports-fsm-constraints) k envs outs)
                   (equal (fq468-uart-clear-frame-pin 'next-guard-clear k outs) 1)
                   (equal (fq468-uart-clear-fanout-pin 'active-seen k outs) 1))
              (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 1)))
   :hints (("Goal"
            :use (fq468-uart-clear-fanout-low-sample-has-no-overrides
                  (:instance fq468-g50-physical-clear-reaches-the-guard-and-ddr-boundary (base-cycle k)))
            :in-theory
            (e/d (fq468-uart-clear-frame-pin fq468-uart-clear-fanout-pin fq468-shell-prefix-pin
                  (:e fq468-uart-clear-frame-ports-fsm-output-map)
                  fq468-guarded-clear-fanout-ports-fsm-output-map fq468-shell-prefix-admission-ports-fsm-output-map
                  fq468-clock fq468-outputs)
                 (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take svex-envlists-ovtestsimilar
                  unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                  (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-uart-clear-frame-qualifies-the-shell-clear-pulse
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-clear-pulse-clock frame envs outs)
             (fq468-shell-qualified-clear-pulse (+ 2 frame) envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-clear-frame-asserts-the-guard-and-ddr-clear-on-the-next-sample (k frame))
                 (:instance fq468-asserted-guard-clear-on-an-active-clock-asserts-the-shell-clear (k (+ 2 frame))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-uart-clear-pulse-clock fq468-uart-clear-shell-clock fq468-shell-qualified-clear-pulse))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-natural-clear-frame-sample-has-a-natural-successor
   (implies (natp k) (natp (+ 2 k)))
   :hints (("Goal" :in-theory (enable natp)))
   :rule-classes nil))

(defthm fq468-g50-uart-clear-frame-and-service-drain-release-a-fresh-command-prefix
  (let* ((outs (fq468-outputs envs initst))
         (pulse (+ 2 k))
         (start (+ 2 pulse))
         (last (+ 2 pulse (* 2 stalls)))
         (release (+ 2 last)))
    (implies (and (natp stalls) (fq468-uart-clear-pulse-clock k envs outs)
                  (fq468-shell-clear-drain-history stalls start envs outs)
                  (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1))
             (and (fq468-shell-qualified-clear-pulse pulse envs outs)
                  (fq468-shell-empty-prefix-state 0 0 release outs)
                  (equal (fq468-shell-clear-drain-pin 'owner-seen release outs) 0))))
  :hints (("Goal"
           :use (fq468-natural-clear-frame-sample-has-a-natural-successor
                 (:instance fq468-g50-uart-clear-frame-qualifies-the-shell-clear-pulse (frame k))
                 (:instance fq468-g50-clear-and-service-drain-return-a-fresh-command-prefix (k (+ 2 k))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-uart-clear-pulse-clock))
           :do-not-induct t))
  :rule-classes nil)
