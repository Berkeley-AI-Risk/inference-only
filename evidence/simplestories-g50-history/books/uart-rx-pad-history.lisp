(in-package "SV")

(include-book "uart-rx-framed-character" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(defund fq468-uart-rx-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-uart-rx-pad-ports-fsm-output-map) k outs))

(defund fq468-uart-rx-state-at (k outs)
  (list (fq468-uart-rx-pin 'phase-seen k outs)
        (fq468-uart-rx-pin 'timer-seen k outs)
        (fq468-uart-rx-pin 'ordinal-seen k outs)
        (fq468-uart-rx-pin 'shift-seen k outs)
        (fq468-uart-rx-pin 'byte-seen k outs)
        (fq468-uart-rx-pin 'next-valid k outs)
        (fq468-uart-rx-pin 'meta-seen k outs)
        (fq468-uart-rx-pin 'sync-seen k outs)))

(defund fq468-uart-rx-pad-input (k envs)
  (lhs-eval-zx '("uart_rx_i") (nth k envs)))

(defund fq468-uart-rx-samples-with-reset (reset k envs outs)
  (and (fq468-clock (fq468-uart-rx-pad-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) reset)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) reset)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) reset)))

(defund fq468-uart-rx-qualified-pad-clock (k envs outs)
  (and (fq468-uart-rx-samples-with-reset 1 k envs outs)
       (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
       (fq468-uart-rx-defined-state (fq468-uart-rx-state-at k outs))))

(defthm fq468-g50-sampled-reset-initializes-the-native-uart-receiver-history
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-rx-samples-with-reset 0 k envs outs)
             (equal (fq468-uart-rx-state-at (+ 2 k) outs) '(0 0 0 0 0 0 1 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-reset-establishes-the-physical-uart-rx-idle-state
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-uart-rx-samples-with-reset fq468-uart-rx-state-at fq468-uart-rx-pin
                            fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq468-uart-rx-pad-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-uart-receiver-advances-from-the-sampled-input-pin
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-rx-qualified-pad-clock k envs outs)
             (equal (fq468-uart-rx-state-at (+ 2 k) outs)
                    (fq468-uart-rx-advance (fq468-uart-rx-pad-input k envs)
                                          (fq468-uart-rx-state-at k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-rx-samples-the-physical-pad-and-updates-the-bridge-byte
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-uart-rx-qualified-pad-clock fq468-uart-rx-samples-with-reset
                            fq468-uart-rx-pad-input fq468-uart-rx-state-at fq468-uart-rx-pin fq468-uart-rx-defined-state
                            fq468-uart-rx-advance fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq468-uart-rx-pad-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-uart-rx-input-window (n k envs)
  (if (zp n)
      nil
    (cons (fq468-uart-rx-pad-input k envs)
          (fq468-uart-rx-input-window (1- n) (+ 2 k) envs))))

(defun fq468-uart-rx-qualified-pad-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-uart-rx-qualified-pad-clock k envs outs)
         (fq468-uart-rx-qualified-pad-window (1- n) (+ 2 k) envs outs))))

(defun fq468-uart-rx-input-contacts (n k envs outs)
  (if (zp n)
      t
    (and (fq468-uart-rx-samples-with-reset 1 k envs outs)
         (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
         (fq468-uart-rx-input-contacts (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-native-uart-input-contacts-preserve-defined-receiver-registers
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-uart-rx-input-contacts n k envs outs)
                  (fq468-uart-rx-defined-state (fq468-uart-rx-state-at k outs)))
             (fq468-uart-rx-qualified-pad-window n k envs outs)))
  :hints (("Goal"
           :induct (fq468-uart-rx-input-contacts n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-uart-rx-qualified-pad-clock)
                           ((tau-system) fq468-outputs fq468-uart-rx-samples-with-reset fq468-uart-rx-pad-input
                            fq468-uart-rx-defined-state fq468-uart-rx-state-at fq468-uart-rx-advance unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-native-uart-receiver-advances-from-the-sampled-input-pin
                 (:instance fq468-uart-rx-model-preserves-the-receiver-register-widths
                   (serial (fq468-uart-rx-pad-input k envs))
                   (registers (fq468-uart-rx-state-at k (fq468-outputs envs initst)))))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-uart-rx-observed-byte-events (n k tick outs)
  (if (zp n)
      nil
    (let* ((next-k (+ 2 k))
           (event-tick (+ 1 tick))
           (next (fq468-uart-rx-state-at next-k outs))
           (later (fq468-uart-rx-observed-byte-events (1- n) next-k event-tick outs)))
      (if (equal (nth 5 next) 1)
          (cons (cons event-tick (nth 4 next)) later)
        later))))

(defthm fq468-g50-uart-bridge-byte-events-follow-the-actual-pad-input-history
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-rx-qualified-pad-window n k envs outs)
             (equal (fq468-uart-rx-observed-byte-events n k tick outs)
                    (fq468-uart-rx-modeled-byte-events (fq468-uart-rx-input-window n k envs)
                                                       (fq468-uart-rx-state-at k outs) tick))))
  :hints (("Goal"
           :induct (fq468-uart-rx-observed-byte-events n k tick (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-uart-rx-qualified-pad-clock
                               fq468-uart-rx-pad-input fq468-uart-rx-state-at fq468-uart-rx-advance)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-native-uart-receiver-advances-from-the-sampled-input-pin
           :do-not-induct t)
          ("Subgoal *1/3"
           :use fq468-g50-native-uart-receiver-advances-from-the-sampled-input-pin
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-framed-uart-input-emits-one-bridge-byte-at-the-exact-stop-sample
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (unsigned-byte-p 8 byte)
                  (equal (fq468-uart-rx-state-at k outs) '(0 0 0 0 0 0 1 1))
                  (equal (fq468-uart-rx-input-window 2170 k envs) (fq468-uart-framed-character 2170 0 byte))
                  (fq468-uart-rx-qualified-pad-window 2170 k envs outs))
             (equal (fq468-uart-rx-observed-byte-events 2170 k 0 outs) (list (cons 2064 byte)))))
  :hints (("Goal"
           :use (fq468-uart-rx-reference-decoder-accepts-one-byte-at-the-exact-stop-bit-sample
                 (:instance fq468-g50-uart-bridge-byte-events-follow-the-actual-pad-input-history (n 2170) (tick 0)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-physical-idle-mark-preserves-the-reset-receiver-state
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq468-uart-rx-input-contacts n k envs outs)
                  (equal (fq468-uart-rx-input-window n k envs) (acl2::repeat n 1))
                  (equal (fq468-uart-rx-state-at k outs) '(0 0 0 0 0 0 1 1)))
             (equal (fq468-uart-rx-state-at (+ k (* 2 n)) outs) '(0 0 0 0 0 0 1 1))))
  :hints (("Goal"
           :induct (fq468-uart-rx-input-contacts n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-uart-rx-samples-with-reset
                               fq468-uart-rx-pad-input fq468-uart-rx-state-at unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-native-uart-receiver-advances-from-the-sampled-input-pin
           :in-theory (enable fq468-uart-rx-qualified-pad-clock acl2::repeat
                              (:executable-counterpart fq468-uart-rx-advance))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-reset-founded-framed-uart-input-determines-the-first-bridge-byte
  (let* ((outs (fq468-outputs envs initst))
         (released (+ 2 reset))
         (start (+ released (* 2 idle-clocks))))
    (implies (and (natp reset) (natp idle-clocks)
                  (fq468-uart-rx-samples-with-reset 0 reset envs outs)
                  (fq468-uart-rx-input-contacts idle-clocks released envs outs)
                  (equal (fq468-uart-rx-input-window idle-clocks released envs) (acl2::repeat idle-clocks 1))
                  (unsigned-byte-p 8 byte)
                  (equal (fq468-uart-rx-input-window 2170 start envs) (fq468-uart-framed-character 2170 0 byte))
                  (fq468-uart-rx-input-contacts 2170 start envs outs))
             (equal (fq468-uart-rx-observed-byte-events 2170 start 0 outs) (list (cons 2064 byte)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-sampled-reset-initializes-the-native-uart-receiver-history (k reset))
                 (:instance fq468-g50-physical-idle-mark-preserves-the-reset-receiver-state
                   (k (+ 2 reset)) (n idle-clocks))
                 (:instance fq468-g50-native-uart-input-contacts-preserve-defined-receiver-registers
                   (k (+ (+ 2 reset) (* 2 idle-clocks))) (n 2170))
                 (:instance fq468-g50-framed-uart-input-emits-one-bridge-byte-at-the-exact-stop-sample
                   (k (+ (+ 2 reset) (* 2 idle-clocks)))))
           :in-theory (disable (tau-system) fq468-outputs fq468-uart-rx-samples-with-reset fq468-uart-rx-state-at
                               fq468-uart-rx-input-contacts fq468-uart-rx-input-window fq468-uart-rx-qualified-pad-window
                               fq468-uart-rx-observed-byte-events fq468-uart-framed-character acl2::repeat unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
