(in-package "SV")

(include-book "projection-normalizer-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-shift-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-shift-step-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-shift-retirement-fsm-output-map) key k outs))

(defund fq468-projection-shift-step-clock (k envs outs)
  (and (fq468-clock (fq468-projection-shift-retirement-fsm-constraints) k envs outs)
       (equal (fq468-projection-shift-step-pin 'reset-seen k outs) 1)
       (equal (fq468-projection-shift-step-pin 'clear-seen k outs) 0)
       (equal (fq468-projection-shift-step-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-projection-shift-step-pin 'rise-clear-seen (+ 1 k) outs) 0)
       (equal (fq468-projection-shift-step-pin 'after-reset-seen (+ 2 k) outs) 1)))

(local (defthm fq468-projection-shift-step-observes-the-request-and-response-registers
  (and (equal (fq468-projection-shift-step-pin 'phase-seen k outs)
              (fq468-projection-shifter-pin 'mode-seen k outs))
       (equal (fq468-projection-shift-step-pin 'phase-seen k outs)
              (fq468-projection-shifter-pin 'response-mode k outs))
       (equal (fq468-projection-shift-step-pin 'next-phase k outs)
              (fq468-projection-shifter-pin 'mode-seen k outs))
       (equal (fq468-projection-shift-step-pin 'valid-seen k outs)
              (fq468-projection-shifter-pin 'old-response-seen k outs))
       (equal (fq468-projection-shift-step-pin 'valid-seen k outs)
              (fq468-projection-find-pin 'response-seen k outs))
       (equal (fq468-projection-shift-step-pin 'next-valid k outs)
              (fq468-projection-shifter-pin 'old-response-seen k outs))
       (equal (fq468-projection-shift-step-pin 'ready-seen k outs)
              (fq468-projection-find-pin 'response-ready k outs))
       (equal (fq468-projection-shift-step-pin 'controller-seen k outs)
              (fq468-projection-find-pin 'phase-seen k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-shift-step-pin fq468-projection-shifter-pin
                                  fq468-projection-find-pin fq468-frame-buffer-pin
                                  fq468-projection-shift-retirement-fsm-output-map
                                  fq468-projection-normalizer-shift-operation-fsm-output-map
                                  fq468-projection-normalizer-find-clock-fsm-output-map)
                                 (lhs-eval-zx lhs-eval-zx-of-cons nth))))))

(defthm fq468-g50-projection-qualified-no-issue-clock-preserves-idle-shifter
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-projection-find-pin 'phase-seen k outs)))
    (implies (and (fq468-projection-shift-step-clock k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (unsigned-byte-p 4 phase)
                  (not (member-equal phase '(5 8))))
             (fq468-projection-shifter-idle-p (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-shifter-stays-idle-outside-issue
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-shift-step-clock
                            fq468-projection-shifter-idle-p fq468-projection-shift-step-pin
                            fq468-projection-find-pin fq468-projection-shifter-pin fq468-frame-buffer-pin
                            fq468-projection-shift-retirement-fsm-output-map
                            fq468-projection-normalizer-shift-operation-fsm-output-map
                            fq468-projection-normalizer-find-clock-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-qualified-response-clock-retires-shifter
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-projection-shift-step-clock k envs outs)
                  (equal (fq468-projection-shifter-pin 'response-mode k outs) 5)
                  (equal (fq468-projection-find-pin 'response-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'response-ready k outs) 1))
             (fq468-projection-shifter-idle-p (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-shift-response-consumption-makes-the-shifter-idle
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-shift-step-clock
                            fq468-projection-shifter-idle-p fq468-projection-shift-step-pin
                            fq468-projection-find-pin fq468-projection-shifter-pin fq468-frame-buffer-pin
                            fq468-projection-shift-retirement-fsm-output-map
                            fq468-projection-normalizer-shift-operation-fsm-output-map
                            fq468-projection-normalizer-find-clock-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
