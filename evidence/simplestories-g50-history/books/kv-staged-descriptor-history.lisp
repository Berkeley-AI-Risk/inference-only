(in-package "SV")

(include-book "kv-staged-descriptor-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-model-descriptor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-ledger" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-staged-descriptor-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-kv-staged-descriptor-ports-fsm-output-map) key k outs))

(defund fq468-kv-staged-descriptor-clock (k envs outs)
  (and (fq468-clock (fq468-kv-staged-descriptor-ports-fsm-constraints) k envs outs)
       (equal (fq468-kv-staged-descriptor-pin 'reset-seen k outs) 1)
       (equal (fq468-kv-staged-descriptor-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-staged-descriptor-pin 'after-reset-seen (+ 2 k) outs) 1)
       (equal (fq468-kv-staged-descriptor-pin 'clear-seen k outs) 0)
       (equal (fq468-kv-staged-descriptor-pin 'rise-clear-seen (+ 1 k) outs) 0)))

(defund fq468-kv-staged-descriptor-accept-clock (k envs outs)
  (and (fq468-kv-staged-descriptor-clock k envs outs)
       (equal (fq468-kv-staged-descriptor-pin 'phase-seen k outs) 0)
       (equal (fq468-kv-staged-descriptor-pin 'terminal-seen k outs) 0)
       (equal (fq468-kv-staged-descriptor-pin 'rise-terminal-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-staged-descriptor-pin 'legal-seen k outs) 1)
       (unsigned-byte-p 3 (fq468-kv-staged-descriptor-pin 'layer-seen k outs))
       (unsigned-byte-p 12 (fq468-kv-staged-descriptor-pin 'position-seen k outs))
       (unsigned-byte-p 8 (fq468-kv-staged-descriptor-pin 'key-code-seen k outs))
       (unsigned-byte-p 8 (fq468-kv-staged-descriptor-pin 'value-code-seen k outs))))

(defund fq468-kv-staged-descriptor (k outs)
  (list (fq468-kv-staged-descriptor-pin 'saved-layer-seen k outs)
        (fq468-kv-staged-descriptor-pin 'saved-position-seen k outs)
        (fq468-kv-staged-descriptor-pin 'saved-key-seen k outs)
        (fq468-kv-staged-descriptor-pin 'saved-value-seen k outs)))

(defthm fq468-g50-accepted-cache-descriptor-is-the-pending-write-descriptor
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k)))
    (implies (and (fq468-kv-staged-descriptor-accept-clock k envs outs)
                  (fq468-kv-native-descriptor-accept-clock k envs outs))
             (and (equal (fq468-kv-staged-descriptor-pin 'phase-seen after outs) 1)
                  (equal (fq468-kv-staged-descriptor-pin 'next-row after outs) 0)
                  (equal (fq468-kv-staged-descriptor after outs)
                         (list (fq468-kv-native-stage-pin 'stage-layer k outs)
                               (fq468-kv-native-stage-pin 'stage-position k outs)
                               (fq468-kv-native-stage-pin 'stage-key-exp k outs)
                               (fq468-kv-native-stage-pin 'stage-value-exp k outs))))))
  :hints (("Goal"
           :use (fq468-g50-kv-native-descriptor-accepts-the-live-layer-position-and-exponents
                 (:instance fq468-g50-legal-cache-stage-begin-captures-the-physical-descriptor
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-kv-staged-descriptor-accept-clock fq468-kv-staged-descriptor-clock
                            fq468-kv-staged-descriptor fq468-kv-staged-descriptor-pin
                            fq468-kv-native-stage-pin fq468-projection-tile-pin fq468-frame-buffer-pin
                            fq468-outputs fq468-clock)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-kv-native-descriptor-accept-clock
                            lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-staged-descriptor-hold-clock (k envs outs)
  (and (fq468-kv-staged-descriptor-clock k envs outs)
       (member-equal (fq468-kv-staged-descriptor-pin 'phase-seen k outs) '(1 2 3))
       (unsigned-byte-p 3 (fq468-kv-staged-descriptor-pin 'saved-layer-seen k outs))
       (unsigned-byte-p 12 (fq468-kv-staged-descriptor-pin 'saved-position-seen k outs))
       (unsigned-byte-p 16 (fq468-kv-staged-descriptor-pin 'saved-key-seen k outs))
       (unsigned-byte-p 16 (fq468-kv-staged-descriptor-pin 'saved-value-seen k outs))))

(local (defthm fq468-g50-cache-staged-descriptor-holds-for-one-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-staged-descriptor-hold-clock k envs outs)
             (equal (fq468-kv-staged-descriptor (+ 2 k) outs)
                    (fq468-kv-staged-descriptor k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-cache-staging-and-write-clocks-retain-the-physical-descriptor
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-kv-staged-descriptor-hold-clock fq468-kv-staged-descriptor-clock
                            fq468-kv-staged-descriptor fq468-kv-staged-descriptor-pin
                            fq468-frame-buffer-pin fq468-outputs fq468-clock)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-kv-staged-descriptor-hold-window (clocks k envs outs)
  (if (zp clocks)
      t
    (and (fq468-kv-staged-descriptor-hold-clock k envs outs)
         (fq468-kv-staged-descriptor-hold-window (1- clocks) (+ 2 k) envs outs))))

(defthm fq468-g50-accepted-cache-descriptor-survives-staging-and-write-clocks
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp clocks) (natp k)
                  (fq468-kv-staged-descriptor-hold-window clocks k envs outs))
             (equal (fq468-kv-staged-descriptor (+ k (* 2 clocks)) outs)
                    (fq468-kv-staged-descriptor k outs))))
  :hints (("Goal"
           :induct (fq468-kv-staged-descriptor-hold-window clocks k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-kv-staged-descriptor-hold-clock
                               fq468-kv-staged-descriptor)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-cache-staged-descriptor-holds-for-one-clock))
  :rule-classes nil)

(local (defthm fq468-kv-staged-descriptor-is-observed-on-the-physical-write-ports
  (equal (fq468-kv-staged-descriptor k outs)
         (list (fq468-kv-write-calendar-pin 'layer-seen k outs)
               (fq468-kv-write-calendar-pin 'position-seen k outs)
               (fq468-kv-write-native-pin 'ke-seen k outs)
               (fq468-kv-write-native-pin 've-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-staged-descriptor fq468-kv-staged-descriptor-pin
                            fq468-kv-write-calendar-pin fq468-kv-write-native-pin
                            fq468-frame-buffer-pin fq468-projection-tile-pin)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil))

(defthm fq468-g50-cache-write-descriptor-uses-the-staged-model-exponents
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k))
         (sample (+ after (* 2 clocks)))
         (key-code (loghead 8 (third key-source)))
         (value-code (loghead 8 (third value-source))))
    (implies (and (natp after) (natp clocks)
                  (fq468-kv-staged-descriptor-accept-clock k envs outs)
                  (fq468-kv-native-descriptor-accept-clock k envs outs)
                  (fq468-kv-model-source-writeback 5 key-source envs outs)
                  (fq468-kv-model-source-writeback 3 value-source envs outs)
                  (fq468-kv-model-descriptor-source-controls key-source 5 key-gap k envs outs)
                  (fq468-kv-model-descriptor-source-controls value-source 3 value-gap k envs outs)
                  (fq468-kv-staged-descriptor-hold-window clocks after envs outs))
             (and (equal (fq468-kv-write-calendar-pin 'layer-seen sample outs)
                         (fq468-kv-native-stage-pin 'layer-seen k outs))
                  (equal (fq468-kv-write-calendar-pin 'position-seen sample outs)
                         (fq468-kv-native-stage-pin 'pos-seen k outs))
                  (equal (fq468-kv-write-native-pin 'ke-seen sample outs) (logapp 8 key-code key-code))
                  (equal (fq468-kv-write-native-pin 've-seen sample outs) (logapp 8 value-code value-code)))))
  :hints (("Goal"
           :use (fq468-g50-kv-model-source-exponents-reach-the-accepted-cache-descriptor
                 fq468-g50-accepted-cache-descriptor-is-the-pending-write-descriptor
                 (:instance fq468-g50-accepted-cache-descriptor-survives-staging-and-write-clocks (k (+ 2 k)))
                 (:instance fq468-kv-staged-descriptor-is-observed-on-the-physical-write-ports
                   (k (+ (+ 2 k) (* 2 clocks))) (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory) '(cons-equal))
           :do-not-induct t))
  :rule-classes nil)
