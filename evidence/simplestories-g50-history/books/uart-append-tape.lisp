(in-package "SV")

(include-book "uart-append-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-clear-frame-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-uart-append-tape-contacts (k envs outs)
  (and (fq468-uart-clear-shell-clock k envs outs)
       (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 0)
       (equal (fq468-shell-prefix-pin 'phase-seen k outs) 0)
       (equal (fq468-shell-prefix-pin 'owner-seen k outs) 0)
       (equal (fq468-shell-prefix-pin 'locked-seen k outs) 1)
       (< (fq468-shell-prefix-pin 'tape-seen k outs) 2048)
       (unsigned-byte-p 1 (fq468-shell-prefix-pin 'hidden-seen k outs))
       (unsigned-byte-p 12 (fq468-shell-prefix-pin 'position-seen k outs))
       (fq468-clock (fq468-first-tape-edge-fsm-constraints) k envs outs)))

(local
 (defthm fq468-uart-shell-and-tape-observe-the-same-append
   (and (equal (fq468-tape-pin 'append-seen k outs) (fq468-shell-prefix-pin 'append-take k outs))
        (equal (fq468-tape-pin 'count-seen k outs) (fq468-shell-prefix-pin 'tape-seen k outs))
        (equal (fq468-tape-pin 'token-seen k outs) (fq468-shell-prefix-pin 'token-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-tape-pin fq468-shell-prefix-pin
                             (:e fq468-first-tape-edge-fsm-output-map) (:e fq468-first-tape-spec)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(local
 (defthm fq468-uart-append-decodes-a-legal-twelve-bit-token
   (implies (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
            (and (unsigned-byte-p 12 (logapp 8 low high))
                 (< (logapp 8 low high) 4019)))
   :hints (("Goal" :in-theory (enable fq468-uart-crc-valid-append-frame-clock)))
   :rule-classes nil))

(defthm fq468-g50-uart-append-is-admitted-at-the-actual-tape-count
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k))
         (count (fq468-shell-prefix-pin 'tape-seen offer outs)))
    (implies (and (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (and (equal (fq468-shell-prefix-pin 'append-take offer outs) 1)
                  (equal (fq468-shell-prefix-pin 'step-take offer outs) 0)
                  (equal (fq468-tape-pin 'count-seen offer outs) count)
                  (equal (fq468-tape-pin 'token-seen offer outs) (logapp 8 low high))
                  (fq468-tape-indexed-append-clock offer envs outs))))
  :hints (("Goal"
           :use (fq468-g50-uart-append-frame-offers-its-exact-payload-token-to-the-shell
                 (:instance fq468-uart-append-decodes-a-legal-twelve-bit-token (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                   (base-cycle (+ 2 k)) (base-cycle+1 (+ 3 k)) (base-cycle+2 (+ 4 k)))
                 (:instance fq468-uart-shell-and-tape-observe-the-same-append
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-append-tape-contacts fq468-uart-clear-shell-clock
                            fq468-tape-indexed-append-clock fq468-shell-prefix-pin fq468-clock fq468-outputs
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-shell-prefix-admission-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p logapp fq468-uart-crc-valid-append-frame-clock
                            fq468-uart-step-frame-pin fq468-terminal-prefixes-match
                            (:e fq468-terminal-prefixes-match) fq468-tape-pin
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-uart-append-installs-its-exact-payload-in-the-physical-tape
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k))
         (count (fq468-shell-prefix-pin 'tape-seen offer outs)))
    (implies (and (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
                  (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
                  (fq468-uart-append-tape-contacts offer envs outs))
             (equal (fq468-tape-watched-word count (+ 2 offer) outs) (logapp 8 low high))))
  :hints (("Goal"
           :use (fq468-g50-uart-append-is-admitted-at-the-actual-tape-count
                 (:instance fq468-g50-qualified-append-selects-one-watched-tape-word
                   (k (+ 2 k))
                   (slot (fq468-shell-prefix-pin 'tape-seen (+ 2 k) (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-uart-append-tape-contacts fq468-uart-clear-shell-clock
                            unsigned-byte-p integer-range-p)
                           ((tau-system) fq468-outputs fq468-clock lhs-eval-zx nth logapp
                            fq468-shell-prefix-pin fq468-tape-pin fq468-tape-indexed-append-clock
                            fq468-tape-watched-word fq468-terminal-prefixes-match
                            fq468-uart-crc-valid-append-frame-clock fq468-uart-step-frame-pin))
           :do-not-induct t))
  :rule-classes nil)
