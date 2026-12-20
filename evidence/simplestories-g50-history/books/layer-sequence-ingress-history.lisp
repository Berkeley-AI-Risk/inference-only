(in-package "SV")

(include-book "layer-sequence-ingress-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-sequence-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-layer-sequence-ingress-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-layer-sequence-ingress-ports-fsm-output-map) name k outs))

(defund fq468-layer-sequence-ingress-clock (k envs outs)
  (let ((rise (+ 1 k)) (after (+ 2 k)))
    (and (fq468-clock (fq468-layer-sequence-ingress-ports-fsm-constraints) k envs outs)
         (equal (fq468-layer-sequence-ingress-pin 'reset-low-seen k outs) 1)
         (equal (fq468-layer-sequence-ingress-pin 'reset-rise-seen rise outs) 1)
         (equal (fq468-layer-sequence-ingress-pin 'reset-after-seen after outs) 1)
         (equal (fq468-layer-sequence-ingress-pin 'clear-low-seen k outs) 0)
         (equal (fq468-layer-sequence-ingress-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-layer-sequence-ingress-pin 'protocol-seen k outs) 0))))

(defund fq468-layer-sequence-ingress-state (phase row position code k outs)
  (and (equal (fq468-layer-sequence-ingress-pin 'phase-seen k outs) phase)
       (equal (fq468-layer-sequence-ingress-pin 'row-seen k outs) row)
       (equal (fq468-layer-sequence-ingress-pin 'position-seen k outs) position)
       (equal (fq468-layer-sequence-ingress-pin 'saved-exp-seen k outs) code)
       (equal (fq468-layer-sequence-ingress-pin 'fault-seen k outs) 0)
       (equal (fq468-layer-sequence-ingress-pin 'layer-seen k outs) 0)
       (equal (fq468-layer-sequence-ingress-pin 'stage-seen k outs) 0)))

(defund fq468-layer-sequence-start-clock (position code k envs outs)
  (and (fq468-layer-sequence-ingress-clock k envs outs)
       (equal (fq468-layer-sequence-ingress-pin 'phase-seen k outs) 0)
       (equal (fq468-layer-sequence-ingress-pin 'fault-seen k outs) 0)
       (equal (fq468-layer-sequence-ingress-pin 'locked-seen k outs) 1)
       (equal (fq468-layer-sequence-ingress-pin 'upstream-seen k outs) 0)
       (equal (fq468-layer-sequence-ingress-pin 'start-seen k outs) 1)
       (equal (fq468-layer-sequence-ingress-pin 'matching-seen k outs) 1)
       (equal (fq468-layer-sequence-ingress-pin 'supplied-pos-seen k outs) position)
       (equal (fq468-layer-sequence-ingress-pin 'exponent-seen k outs) code)
       (unsigned-byte-p 11 position) (unsigned-byte-p 8 code) (signed-byte-p 6 (logext 8 code))))

(defthm fq468-g50-qualified-position-admission-opens-the-owned-zero-row-ingress
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-layer-sequence-start-clock position code k envs outs)
             (fq468-layer-sequence-ingress-state 1 0 position code (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-semantic-position-admission-installs-the-layer-zero-ingress-owner
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-layer-sequence-start-clock fq468-layer-sequence-ingress-clock
                            fq468-layer-sequence-ingress-state fq468-layer-sequence-ingress-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p signed-byte-p logext
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-layer-sequence-row-sample (valid row k envs outs)
  (let ((index (fq468-layer-sequence-ingress-pin 'index-seen k outs))
        (last (fq468-layer-sequence-ingress-pin 'last-seen k outs))
        (word (fq468-layer-sequence-ingress-pin 'word-seen k outs)))
    (and (fq468-layer-sequence-ingress-clock k envs outs)
         (equal (fq468-layer-sequence-ingress-pin 'valid-seen k outs) valid)
         (unsigned-byte-p 8 index) (unsigned-byte-p 1 last) (unsigned-byte-p 16 word)
         (implies (equal valid 1)
                  (and (equal index row) (equal last (if (equal row 255) 1 0)) (not (equal word 32768)))))))

(defthm fq468-g50-qualified-ingress-clock-holds-or-writes-the-owned-row
  (let* ((outs (fq468-outputs envs initst))
         (take (equal valid 1))
         (last (and take (equal row 255))))
    (implies (and (unsigned-byte-p 8 row) (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (unsigned-byte-p 1 valid)
                  (fq468-layer-sequence-ingress-state 1 row position code k outs)
                  (fq468-layer-sequence-row-sample valid row k envs outs))
             (and (equal (fq468-layer-sequence-ingress-pin 'written k outs) valid)
                  (fq468-layer-sequence-ingress-state
                   (if last 2 1) (cond (last 0) (take (1+ row)) (t row)) position code (+ 2 k) outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-semantic-ingress-advances-only-on-an-ordered-row
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-layer-sequence-row-sample fq468-layer-sequence-ingress-clock
                            fq468-layer-sequence-ingress-state fq468-layer-sequence-ingress-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs
                            unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-layer-sequence-row-window (stalls row k envs outs)
  (and (fq468-layer-sequence-row-sample (if (zp stalls) 1 0) row k envs outs)
       (or (zp stalls) (fq468-layer-sequence-row-window (1- stalls) row (+ 2 k) envs outs))))

(defthm fq468-g50-owned-ingress-row-advances-after-the-sampled-valid-stalls
  (let* ((outs (fq468-outputs envs initst))
         (after (+ k (* 2 (+ 1 stalls))))
         (last (equal row 255)))
    (implies (and (natp k) (natp stalls) (unsigned-byte-p 8 row) (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (fq468-layer-sequence-ingress-state 1 row position code k outs)
                  (fq468-layer-sequence-row-window stalls row k envs outs))
             (fq468-layer-sequence-ingress-state
              (if last 2 1) (if last 0 (1+ row)) position code after outs)))
  :hints (("Goal"
           :induct (fq468-layer-sequence-row-window stalls row k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-layer-sequence-row-sample
                               fq468-layer-sequence-ingress-state fq468-layer-sequence-ingress-pin unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq468-g50-qualified-ingress-clock-holds-or-writes-the-owned-row (valid 1)))
           :in-theory (enable (:e unsigned-byte-p))
           :do-not-induct t)
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-qualified-ingress-clock-holds-or-writes-the-owned-row (valid 0)))
           :in-theory (enable (:e unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-layer-sequence-ingress-calendar (gaps row k envs outs)
  (if (endp gaps)
      t
    (and (natp (car gaps))
         (fq468-layer-sequence-row-window (car gaps) row k envs outs)
         (fq468-layer-sequence-ingress-calendar
          (cdr gaps) (1+ row) (+ k (* 2 (+ 1 (car gaps)))) envs outs))))

(defun fq468-layer-sequence-ingress-end (gaps k)
  (if (endp gaps)
      k
    (fq468-layer-sequence-ingress-end (cdr gaps) (+ k (* 2 (+ 1 (car gaps)))))))

(local (defthm fq468-g50-remaining-native-ingress-rows-open-rms-at-the-owned-position
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-layer-sequence-ingress-end gaps k)))
    (implies (and (natp k) (unsigned-byte-p 8 row) (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (equal (+ row (len gaps)) 256)
                  (fq468-layer-sequence-ingress-state 1 row position code k outs)
                  (fq468-layer-sequence-ingress-calendar gaps row k envs outs))
             (fq468-layer-sequence-ingress-state 2 0 position code end outs)))
  :hints (("Goal"
           :induct (fq468-layer-sequence-ingress-calendar gaps row k envs (fq468-outputs envs initst))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-layer-sequence-ingress-state fq468-layer-sequence-row-window))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-owned-ingress-row-advances-after-the-sampled-valid-stalls (stalls (car gaps))))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-layer-sequence-ingress-state-shares-the-native-stage-observers
  (implies (fq468-layer-sequence-ingress-state phase row position code k outs)
           (fq468-hidden-rms-sequencer-owns-stage phase 0 0 position k outs))
  :hints (("Goal"
           :in-theory (enable fq468-layer-sequence-ingress-state fq468-hidden-rms-sequencer-owns-stage
                              fq468-layer-sequence-ingress-pin fq468-successor-sequence-pin fq468-frame-buffer-pin
                              (:e fq468-layer-sequence-ingress-ports-fsm-output-map)
                              (:e fq468-successor-sequence-ports-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-admitted-position-and-all-native-ingress-rows-reach-layer-zero-rms-offer
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-layer-sequence-ingress-end gaps (+ 2 k))))
    (implies (and (natp k) (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (fq468-layer-sequence-start-clock position code k envs outs)
                  (equal (len gaps) 256)
                  (fq468-layer-sequence-ingress-calendar gaps 0 (+ 2 k) envs outs))
             (and (fq468-layer-sequence-ingress-state 2 0 position code end outs)
                  (fq468-hidden-rms-sequencer-owns-stage 2 0 0 position end outs))))
  :hints (("Goal"
           :use (fq468-g50-qualified-position-admission-opens-the-owned-zero-row-ingress
                 (:instance fq468-g50-remaining-native-ingress-rows-open-rms-at-the-owned-position
                   (row 0) (k (+ 2 k)))
                 (:instance fq468-layer-sequence-ingress-state-shares-the-native-stage-observers
                   (phase 2) (row 0) (k (fq468-layer-sequence-ingress-end gaps (+ 2 k)))
                   (outs (fq468-outputs envs initst))))
           :in-theory (disable (tau-system) fq468-outputs fq468-layer-sequence-start-clock
                               fq468-layer-sequence-ingress-state fq468-layer-sequence-ingress-calendar
                               (:e fq468-layer-sequence-ingress-calendar) fq468-layer-sequence-ingress-end
                               fq468-hidden-rms-sequencer-owns-stage unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
