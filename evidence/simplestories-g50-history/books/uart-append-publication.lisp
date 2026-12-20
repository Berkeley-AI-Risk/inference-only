(in-package "SV")

(include-book "uart-framed-live-append" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-cleared-tape-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-uart-append-payload-stays-within-vocabulary
   (implies (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
            (< (logapp 8 low high) 4019))
   :hints (("Goal"
            :in-theory (union-theories (theory 'minimal-theory) '(fq468-uart-crc-valid-append-frame-clock))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-uart-append-next-count-and-tape-port-observe-the-same-register
   (equal (fq468-shell-prefix-pin 'next-tape k outs) (fq468-tape-pin 'count-seen k outs))
   :hints (("Goal"
            :in-theory (e/d (fq468-tape-pin fq468-shell-prefix-pin
                             (:e fq468-first-tape-edge-fsm-output-map) (:e fq468-first-tape-spec)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(defthm fq468-g50-a-qualified-uart-append-advances-the-physical-tape-count
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k))
         (count (fq468-tape-pin 'count-seen offer outs)))
    (implies (and (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (and (natp count)
                  (equal (fq468-tape-pin 'count-seen (+ 2 offer) outs) (+ 1 count)))))
  :hints (("Goal"
           :use (fq468-g50-uart-append-frame-offers-its-exact-payload-token-to-the-shell
                 fq468-g50-uart-append-is-admitted-at-the-actual-tape-count
                 (:instance fq468-uart-append-payload-stays-within-vocabulary
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                   (base-cycle (+ 2 k)) (base-cycle+1 (+ 3 k)) (base-cycle+2 (+ 4 k)))
                 (:instance fq468-uart-append-next-count-and-tape-port-observe-the-same-register
                   (k (+ 4 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-append-tape-contacts fq468-uart-clear-shell-clock
                            fq468-tape-indexed-append-clock fq468-shell-prefix-pin fq468-clock fq468-outputs
                            unsigned-byte-p integer-range-p (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-shell-prefix-admission-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take logapp fq468-uart-crc-valid-append-frame-clock
                            fq468-uart-step-frame-pin fq468-terminal-prefixes-match
                            (:e fq468-terminal-prefixes-match) fq468-tape-pin
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-a-qualified-uart-append-publishes-its-payload-at-the-next-visible-slot
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k))
         (count (fq468-tape-pin 'count-seen offer outs)))
    (implies (and (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (equal (fq468-shell-tape-publications 1 offer envs outs)
                    (list (cons count (logapp 8 low high))))))
  :hints (("Goal"
           :use (fq468-g50-a-qualified-uart-append-advances-the-physical-tape-count
                 fq468-g50-uart-append-is-admitted-at-the-actual-tape-count
                 (:instance fq468-uart-append-payload-stays-within-vocabulary
                   (outs (fq468-outputs envs initst))))
           :expand ((fq468-shell-tape-publications 1 (+ 2 k) envs (fq468-outputs envs initst)))
           :in-theory (e/d (fq468-shell-tape-write-token)
                           ((tau-system) fq468-outputs fq468-tape-pin fq468-tape-indexed-append-clock
                            fq468-shell-tape-generated-write-clock logapp))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-a-framed-append-publishes-the-exact-token-in-the-live-epoch-tape
  (let* ((outs (fq468-outputs envs initst))
         (frame (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior))
         (offer (+ 2 frame))
         (count (fq468-tape-pin 'count-seen offer outs)))
    (implies (and (fq468-uart-framed-parser-input
                   (fq468-uart-framed-command-bytes 0 low high) idle-clocks previous prior envs outs)
                  (equal (car (fq468-uart-request-prefix-at (+ 2 prior) outs)) 0)
                  (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) frame envs outs)
                  (equal (fq468-uart-request-prefix-pin 'phase-seen frame outs) 0)
                  (unsigned-byte-p 8 low) (unsigned-byte-p 4 high) (< (logapp 8 low high) 4019)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (and (natp count)
                  (equal (fq468-tape-pin 'count-seen (+ 2 offer) outs) (+ 1 count))
                  (equal (fq468-shell-tape-publications 1 offer envs outs)
                         (list (cons count (logapp 8 low high)))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-a-physical-request-has-the-modeled-fields-and-crc-at-its-final-byte
                   (opcode 0))
                 (:instance fq468-g50-the-checked-append-request-qualifies-the-exact-shell-command-clock
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior)))
                 (:instance fq468-g50-a-qualified-uart-append-advances-the-physical-tape-count
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior)))
                 (:instance fq468-g50-a-qualified-uart-append-publishes-its-payload-at-the-next-visible-slot
                   (k (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-uart-checked-request-at (:executable-counterpart unsigned-byte-p)))
           :do-not-induct t))
  :rule-classes nil)
