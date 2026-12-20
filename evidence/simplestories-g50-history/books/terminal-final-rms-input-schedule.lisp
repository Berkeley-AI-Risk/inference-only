(in-package "SV")

(include-book "terminal-final-rms-lane-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-final-rms-child-capture-live (k outs)
  (and (equal (qfn-state-at k outs) (acl2::nrm-capture))
       (equal (qfn-i-reset-n-at k outs) 1)
       (equal (qfn-h-clear-at k outs) 0)
       (equal (qfn-h-upfault-at k outs) 0)
       (equal (qfn-fault-at k outs) 0)
       (< (qfn-cycles-at k outs) 2000000)))

(defthm fq468-g50-final-rms-live-child-capture-is-ready-for-its-input
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp k) (qfn-physical-clock k envs outs)
                  (qfn-regs-ok-at k outs) (qfn-signals-ok-at k envs outs)
                  (qfn-range-at k outs) (fq468-final-rms-child-capture-live k outs))
             (equal (qfn-o-inrdy-at k outs) 1)))
  :hints (("Goal"
           :use qfn-cycle-follows-the-model
           :in-theory (e/d (fq468-final-rms-child-capture-live qfn-model-state-at qfn-model-input-at
                            acl2::nrm-live acl2::nrm-input-ready)
                           (fsm-eval g50-candidate-board-fsm qfn-physical-clock
                            qfn-regs-ok-at qfn-signals-ok-at qfn-range-at
                            acl2::nrm-state-p acl2::nrm-input-p acl2::nrm-cycle
                            acl2::nrm-start-ready acl2::nrm-result-valid acl2::nrm-done-valid
                            acl2::nrm-busy logext))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-final-rms-controller-offers-input (k outs)
  (and (equal (fq468-final-rms-raw-input-pin 'service-state-seen k outs) 13)
       (equal (fq468-final-rms-raw-input-pin 'service-live-seen k outs) 1)))

(defund fq468-final-rms-input-schedule-clock (k envs outs)
  (and (natp k)
       (qfn-physical-clock k envs outs)
       (lhprobe-constraintlist-overridemux-eval
        (fq468-final-rms-raw-input-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (unsigned-byte-p 5 (fq468-final-rms-raw-input-pin 'service-state-seen k outs))
       (unsigned-byte-p 1 (fq468-final-rms-raw-input-pin 'service-live-seen k outs))
       (unsigned-byte-p 8 (fq468-final-rms-raw-input-pin 'lane-seen k outs))
       (implies (fq468-final-rms-controller-offers-input k outs)
                (and (qfn-regs-ok-at k outs) (qfn-signals-ok-at k envs outs)
                     (qfn-range-at k outs) (fq468-final-rms-child-capture-live k outs)))))

(local
 (defthm fq468-final-rms-input-schedule-low-sample-has-no-overrides
   (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
            (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
   :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-schedule-has-an-unforced-low-sample
   (implies (fq468-final-rms-input-schedule-clock k envs outs)
            (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-input-schedule-low-sample-has-no-overrides
                             (samples (nthcdr k envs))))
            :in-theory (e/d (fq468-final-rms-input-schedule-clock qfn-physical-clock)
                            ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                             svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                             fq468-final-rms-controller-offers-input fq468-final-rms-raw-input-pin
                             qfn-control-at nth nthcdr take))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-controller-offer-is-the-physical-normalizer-valid
   (equal (fq468-final-rms-raw-input-pin 'input-valid k outs) (qfn-h-inv-at k outs))
   :hints (("Goal" :in-theory (e/d (fq468-final-rms-raw-input-pin qfn-h-inv-at qfn$h-inv)
                                  (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-clock-includes-its-low-sample
   (implies (fq468-final-rms-input-schedule-clock k envs outs)
            (<= (+ 1 k) (len envs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-final-rms-input-schedule-clock qfn-physical-clock)
                            (qfn-control-at
                             svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))))
   :rule-classes nil))

(defthm fq468-g50-final-rms-accepts-a-raw-input-on-each-qualified-controller-offer
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-final-rms-input-schedule-clock k envs outs)
             (equal (fq468-final-rms-normalizer-takes-input k outs)
                    (fq468-final-rms-controller-offers-input k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-normalizer-offer-is-indexed-by-the-rms-controller
                            (base-cycle k))
                 (:instance fq468-final-rms-input-schedule-has-an-unforced-low-sample
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-final-rms-controller-offer-is-the-physical-normalizer-valid
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-final-rms-input-clock-includes-its-low-sample
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 fq468-g50-final-rms-live-child-capture-is-ready-for-its-input)
           :in-theory (e/d (fq468-final-rms-input-schedule-clock fq468-final-rms-controller-offers-input
                            fq468-final-rms-normalizer-takes-input fq468-final-rms-raw-input-pin)
                           ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            qfn-physical-clock qfn-regs-ok-at qfn-signals-ok-at qfn-range-at
                            fq468-final-rms-child-capture-live))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-final-rms-input-schedule-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-final-rms-input-schedule-clock k envs outs)
         (fq468-final-rms-input-schedule-window (1- n) (+ 2 k) envs outs))))

(defun fq468-final-rms-controller-offer-calendar (n k outs)
  (if (zp n)
      nil
    (let ((tail (fq468-final-rms-controller-offer-calendar (1- n) (+ 2 k) outs)))
      (if (fq468-final-rms-controller-offers-input k outs)
          (cons k tail)
        tail))))

(defthm fq468-g50-final-rms-input-calendar-follows-the-physical-controller-offers
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-final-rms-input-schedule-window n k envs outs)
             (equal (fq468-final-rms-normalizer-input-calendar n k outs)
                    (fq468-final-rms-controller-offer-calendar n k outs))))
  :hints (("Goal"
           :induct (fq468-final-rms-input-schedule-window
                    n k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-final-rms-input-schedule-clock
                               fq468-final-rms-normalizer-takes-input fq468-final-rms-controller-offers-input)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-final-rms-accepts-a-raw-input-on-each-qualified-controller-offer
           :do-not-induct t))
  :rule-classes nil)
