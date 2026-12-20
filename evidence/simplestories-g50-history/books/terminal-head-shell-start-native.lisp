(in-package "SV")

(include-book "terminal-head-start-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-offers-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-start-route-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-native-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-offer-environment (k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-start-offers-fsm-constraints)
                                              (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(defund fq468-g50-head-datapath-live (k envs outs)
  (let ((dp (fq468-head-start-datapath-fsm-output-map)))
    (and (fq468-g50-head-shell-clock-environment k envs outs)
         (equal (fq468-projection-tile-pin 'rl-seen dp k outs) 1)
         (equal (fq468-projection-tile-pin 'rr-seen dp (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'ra-seen dp (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'lock-seen dp k outs) 1)
         (equal (fq468-projection-tile-pin 'clear-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'fail-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'up-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'child-seen dp k outs) 0))))

(defund fq468-g50-head-datapath-can-start (k outs)
  (let ((dp (fq468-head-start-datapath-fsm-output-map)))
    (and (equal (fq468-projection-tile-pin 'phase-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'sd-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'sv-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'owner-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'pb-seen dp k outs) 0)
         (equal (fq468-projection-tile-pin 'lb-seen dp k outs) 0))))

(defund fq468-g50-head-start-route-open (k envs outs)
  (let ((route (fq468-head-start-route-fsm-output-map)))
    (and (natp k) (< k (len envs))
         (lhprobe-constraintlist-overridemux-eval (fq468-head-start-route-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-projection-tile-pin 'busy-seen route k outs) 0)
         (equal (fq468-projection-tile-pin 'sequence-start-seen route k outs) 0))))

(local
 (defthm fq468-shell-head-start-observes-the-physical-semantic-route
   (let ((shell (fq468-head-start-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (route (fq468-head-start-route-fsm-output-map)))
     (and (equal (fq468-projection-tile-pin 'head-valid shell k outs)
                 (fq468-projection-tile-pin 'shell-valid-seen route k outs))
          (equal (fq468-projection-tile-pin 'datapath-valid route k outs)
                 (fq468-projection-tile-pin 'hv-seen dp k outs))
          (equal (fq468-projection-tile-pin 'head-exponent shell k outs)
                 (fq468-projection-tile-pin 'of-seen dp k outs))
          (equal (fq468-projection-tile-pin 'hr-seen shell k outs)
                 (fq468-projection-tile-pin 'shell-ready route k outs))
          (equal (fq468-projection-tile-pin 'dp-ready-seen route k outs)
                 (fq468-projection-tile-pin 'head-ready dp k outs))))
   :hints (("Goal" :in-theory (e/d (fq468-projection-tile-pin) (lhs-eval-zx nth))))
   :rule-classes nil))

(defthm fq468-g50-head-start-delivers-the-retained-final-rms-exponent
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-start-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen shell k outs))
         (next (+ 2 k)))
    (implies (and (fq468-g50-head-shell-live-clock k envs outs)
                  (fq468-g50-head-offer-environment k envs outs)
                  (fq468-g50-head-start-route-open k envs outs)
                  (fq468-g50-head-datapath-live k envs outs)
                  (fq468-g50-head-datapath-can-start k outs)
                  (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 16)
                  (unsigned-byte-p 8 exponent))
             (and (equal (fq468-projection-tile-pin 'head-transfer shell k outs) 1)
                  (equal (fq468-projection-tile-pin 'head-transfer dp k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase-seen shell next outs) 17)
                  (equal (fq468-projection-tile-pin 'exp-seen shell next outs) exponent)
                  (equal (fq468-projection-tile-pin 'phase-seen dp next outs) 8)
                  (equal (fq468-projection-tile-pin 'saved-seen dp next outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen dp next outs) 0)
                  (equal (fq468-projection-tile-pin 'done-seen dp next outs) 0)
                  (equal (fq468-projection-tile-pin 'started-seen dp next outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-shell-head-start-observes-the-physical-semantic-route
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-live-shell-offers-head-start-with-the-final-rms-exponent (base-cycle k))
                 (:instance fq468-g50-idle-sequence-passes-the-shell-head-start-to-the-datapath (base-cycle k))
                 (:instance fq468-g50-idle-sequence-passes-the-datapath-head-start-ready-to-the-shell (base-cycle k))
                 (:instance fq468-g50-shell-head-start-offers-the-retained-final-rms-exponent
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-datapath-accepts-the-head-start-and-captures-its-exponent
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment
                            fq468-g50-head-offer-environment fq468-g50-head-start-route-open fq468-g50-head-datapath-live
                            fq468-g50-head-datapath-can-start fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
