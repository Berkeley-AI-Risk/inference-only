(in-package "SV")

(include-book "terminal-final-rms-divider-phase-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-gain-phase" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-input-schedule" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-final-rms-controller-quiet-window (n k outs)
  (if (zp n)
      t
    (and (not (fq468-final-rms-controller-offers-input k outs))
         (fq468-final-rms-controller-quiet-window (1- n) (+ 2 k) outs))))

(local
 (defthm fq468-final-rms-offer-check-observes-the-divider-and-gain-state
   (and (equal (fq468-final-rms-raw-input-pin 'service-state-seen k outs)
               (fqdf-p 'phase-seen k outs))
        (equal (fq468-final-rms-gain-pin 'phase-seen k outs)
               (fqdf-p 'phase-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-final-rms-raw-input-pin fq468-final-rms-gain-pin fqdf-p)
                            (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-controller-cannot-offer-outside-raw-issue
   (implies (not (equal (fqdf-p 'phase-seen k outs) 13))
            (not (fq468-final-rms-controller-offers-input k outs)))
   :hints (("Goal"
            :use fq468-final-rms-offer-check-observes-the-divider-and-gain-state
            :in-theory (e/d (fq468-final-rms-controller-offers-input)
                            (fqdf-p fq468-final-rms-raw-input-pin))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-divider-digit-window-has-no-raw-offers
   (implies (fq468-final-rms-divider-phase-window n k lane outs)
            (fq468-final-rms-controller-quiet-window n k outs))
   :hints (("Goal"
            :induct (fq468-final-rms-divider-phase-window n k lane outs)
            :in-theory (disable fqdf-p fq468-final-rms-controller-offers-input))
           ("Subgoal *1/2" :use fq468-final-rms-controller-cannot-offer-outside-raw-issue))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-quiet-window-concatenates-adjacent-clocks
   (implies (and (natp n) (natp m) (natp k)
                 (fq468-final-rms-controller-quiet-window n k outs)
                 (fq468-final-rms-controller-quiet-window m (+ k (* 2 n)) outs))
            (fq468-final-rms-controller-quiet-window (+ n m) k outs))
   :hints (("Goal"
            :induct (fq468-final-rms-controller-quiet-window n k outs)
            :in-theory (disable fq468-final-rms-controller-offers-input))
           ("Subgoal *1/2"
            :expand ((fq468-final-rms-controller-quiet-window (+ n m) k outs))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-two-quiet-clocks-form-a-window
   (implies (and (not (fq468-final-rms-controller-offers-input k outs))
                 (not (fq468-final-rms-controller-offers-input (+ 2 k) outs)))
            (fq468-final-rms-controller-quiet-window 2 k outs))
   :hints (("Goal"
            :expand ((fq468-final-rms-controller-quiet-window 2 k outs)
                     (fq468-final-rms-controller-quiet-window 1 (+ 2 k) outs)
                     (fq468-final-rms-controller-quiet-window 0 (+ 4 k) outs))
            :in-theory (disable fq468-final-rms-controller-offers-input)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-lane-computation-keeps-the-raw-input-closed-until-the-offer-clock
  (let* ((outs (fq468-outputs envs initst))
         (request (+ 2 read))
         (divide (+ 4 read))
         (response (+ 60 read))
         (gain (+ 62 read)))
    (implies (and (natp read)
                  (fq468-final-divider-lane-read read lane envs outs)
                  (fqdf-start request lane word den envs outs)
                  (fqdj-window 28 divide envs outs)
                  (fqdf-health response envs outs)
                  (fq468-final-rms-gain-clock gain envs outs))
             (fq468-final-rms-controller-quiet-window 33 read outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-divider-admission-owns-its-29-clock-phase-window (k (+ 2 read)))
                 (:instance fqdj-selected-response-is-stored-clipped-for-the-gamma-multiply (k (+ 2 read)))
                 (:instance fq468-g50-final-rms-live-gain-opens-the-scaling-clock (k (+ 62 read)))
                 (:instance fq468-final-rms-offer-check-observes-the-divider-and-gain-state
                            (k (+ 62 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-offer-check-observes-the-divider-and-gain-state
                            (k (+ 64 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-controller-cannot-offer-outside-raw-issue
                            (k read) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-controller-cannot-offer-outside-raw-issue
                            (k (+ 2 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-controller-cannot-offer-outside-raw-issue
                            (k (+ 62 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-controller-cannot-offer-outside-raw-issue
                            (k (+ 64 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-divider-digit-window-has-no-raw-offers
                            (n 29) (k (+ 4 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-two-quiet-clocks-form-a-window
                            (k read) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-two-quiet-clocks-form-a-window
                            (k (+ 62 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-quiet-window-concatenates-adjacent-clocks
                            (n 29) (m 2) (k (+ 4 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-quiet-window-concatenates-adjacent-clocks
                            (n 2) (m 31) (k read) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-final-divider-lane-read fqdf-start)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fqdf-health fqdf-p
                            fqdf-reply fqdf-gamma fqdj-window fq468-final-rms-divider-phase-window
                            fq468-final-rms-controller-quiet-window fq468-final-rms-controller-offers-input
                            fq468-final-rms-gain-clock fq468-final-rms-gain-pin fq468-final-rms-raw-input-pin
                            acl2::ssv-rne-div loghead logext ash))
           :do-not-induct t))
  :rule-classes nil)
