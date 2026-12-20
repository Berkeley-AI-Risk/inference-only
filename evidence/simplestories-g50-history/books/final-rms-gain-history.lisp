(in-package "SV")

(include-book "final-rms-gain-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-final-rms-gain-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-final-rms-gain-edge-fsm-output-map)))
               (nth k outs)))

(defund fq468-final-rms-gain-clock (k envs outs)
  (and (fq468-clock (fq468-final-rms-gain-edge-fsm-constraints) k envs outs)
       (equal (fq468-final-rms-gain-pin 'reset-seen k outs) 1)
       (equal (fq468-final-rms-gain-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-final-rms-gain-pin 'after-reset-seen (+ 2 k) outs) 1)
       (equal (fq468-final-rms-gain-pin 'clear-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'rise-clear-seen (+ 1 k) outs) 0)
       (equal (fq468-final-rms-gain-pin 'lock-seen k outs) 1)
       (equal (fq468-final-rms-gain-pin 'fault-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'upstream-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'start-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'input-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'normfault-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'rootvalid-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'divvalid-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'normvalid-seen k outs) 0)
       (equal (fq468-final-rms-gain-pin 'normdone-seen k outs) 0)
       (unsigned-byte-p 1 (fq468-final-rms-gain-pin 'resultready-seen k outs))
       (unsigned-byte-p 1 (fq468-final-rms-gain-pin 'doneready-seen k outs))
       (unsigned-byte-p 32 (fq468-final-rms-gain-pin 'ticks-seen k outs))
       (< (fq468-final-rms-gain-pin 'ticks-seen k outs) 1999999)))

(local (defthm fq468-final-gain-registered-values-are-visible-on-the-next-sample
  (and (equal (fq468-final-rms-gain-pin 'nextphase k outs)
              (fq468-final-rms-gain-pin 'phase-seen k outs))
       (equal (fq468-final-rms-gain-pin 'nextlane k outs)
              (fq468-final-rms-gain-pin 'lane-seen k outs))
       (equal (fq468-final-rms-gain-pin 'nextweight k outs)
              (fq468-final-rms-gain-pin 'weight-seen k outs))
       (equal (fq468-final-rms-gain-pin 'nextraw k outs)
              (fq468-final-rms-raw-input-pin 'raw-seen k outs))
       (equal (fq468-final-rms-gain-pin 'nextexp k outs)
              (fq468-final-rms-raw-input-pin 'exponent-seen k outs))
       (equal (fq468-final-rms-gain-pin 'phase-seen k outs)
              (fq468-final-rms-raw-input-pin 'service-state-seen k outs))
       (equal (fq468-final-rms-gain-pin 'lane-seen k outs)
              (fq468-final-rms-raw-input-pin 'lane-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-final-rms-gain-pin fq468-final-rms-raw-input-pin)))
  :rule-classes nil))

(local (fgl::def-fgl-thm fq468-final-gain-weight-product-fits
  (implies (and (unsigned-byte-p 16 unit) (unsigned-byte-p 10 coefficient))
           (let ((product (* (logext 10 coefficient) (logext 16 unit))))
             (and (equal (logext 26 (loghead 26 product)) product)
                  (<= -16777216 product) (<= product 16777216)
                  (unsigned-byte-p 26 (loghead 26 product)))))
  :rule-classes nil))


(local
 (defthm fq468-final-gain-registers-the-selected-product
   (let* ((outs (fq468-outputs envs initst))
          (unit (fq468-final-rms-gain-pin 'unit-seen k outs))
          (coefficient (fq468-final-rms-gain-pin 'coefficient-seen k outs))
          (lane (fq468-final-rms-gain-pin 'lane-seen k outs)))
     (implies (and (fq468-final-rms-gain-clock k envs outs)
                   (equal (fq468-final-rms-gain-pin 'phase-seen k outs) 11)
                   (unsigned-byte-p 16 unit) (unsigned-byte-p 10 coefficient)
                   (unsigned-byte-p 8 lane))
              (and (equal (fq468-final-rms-gain-pin 'phase-seen (+ 2 k) outs) 12)
                   (equal (fq468-final-rms-gain-pin 'lane-seen (+ 2 k) outs) lane)
                   (equal (fq468-final-rms-gain-pin 'weight-seen (+ 2 k) outs)
                          (loghead 26 (* (logext 10 coefficient) (logext 16 unit)))))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-registers-the-gamma-product
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-final-gain-registered-values-are-visible-on-the-next-sample
                             (k (+ 2 k)) (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-outputs fq468-clock fq468-final-rms-gain-clock fq468-final-rms-gain-pin)
                            (fsm-eval g50-candidate-board-fsm fq468-final-rms-raw-input-pin
                             lhs-eval-zx nth nthcdr take lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar unsigned-byte-p loghead logext))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-scale-registers-the-selected-raw-word
   (let* ((outs (fq468-outputs envs initst))
          (weight (fq468-final-rms-gain-pin 'weight-seen k outs))
          (lane (fq468-final-rms-gain-pin 'lane-seen k outs)))
     (implies (and (fq468-final-rms-gain-clock k envs outs)
                   (equal (fq468-final-rms-gain-pin 'phase-seen k outs) 12)
                   (unsigned-byte-p 26 weight) (unsigned-byte-p 8 lane)
                   (<= -16777216 (logext 26 weight)) (<= (logext 26 weight) 16777216)
                   (equal (fq468-final-rms-gain-pin 'multiplier-seen k outs) 23930)
                   (equal (fq468-final-rms-gain-pin 'gammaexp-seen k outs) 249))
              (and (equal (fq468-final-rms-raw-input-pin 'service-state-seen (+ 2 k) outs) 13)
                   (equal (fq468-final-rms-raw-input-pin 'lane-seen (+ 2 k) outs) lane)
                   (equal (fq468-final-rms-raw-input-pin 'raw-seen (+ 2 k) outs)
                          (loghead 50 (* (logext 26 weight) 23930)))
                   (equal (fq468-final-rms-raw-input-pin 'exponent-seen (+ 2 k) outs) 222))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-registers-the-detached-scaled-product
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-final-gain-registered-values-are-visible-on-the-next-sample
                             (k (+ 2 k)) (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-outputs fq468-clock fq468-final-rms-gain-clock fq468-final-rms-gain-pin)
                            (fsm-eval g50-candidate-board-fsm fq468-final-rms-raw-input-pin
                             lhs-eval-zx nth nthcdr take lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar unsigned-byte-p loghead logext))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-offers-the-selected-raw-word
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (natp k) (< k (len envs))
                   (unsigned-byte-p 8 lane)
                   (equal (fq468-final-rms-raw-input-pin 'service-state-seen k outs) 13)
                   (equal (fq468-final-rms-raw-input-pin 'service-live-seen k outs) 1)
                   (equal (fq468-final-rms-raw-input-pin 'lane-seen k outs) lane)
                   (lhprobe-constraintlist-overridemux-eval
                    (fq468-final-rms-raw-input-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
                   (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))
              (and (equal (fq468-final-rms-raw-input-pin 'input-valid k outs) 1)
                   (equal (fq468-final-rms-raw-input-pin 'input-row k outs) lane)
                   (equal (fq468-final-rms-raw-input-pin 'input-last k outs) (if (equal lane 255) 1 0))
                   (equal (fq468-final-rms-raw-input-pin 'input-raw k outs)
                          (fq468-final-rms-raw-input-pin 'raw-seen k outs))
                   (equal (fq468-final-rms-raw-input-pin 'input-exponent k outs)
                          (fq468-final-rms-raw-input-pin 'exponent-seen k outs)))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-normalizer-offer-is-indexed-by-the-rms-controller (base-cycle k))
                  (:instance fq468-g50-final-normalizer-input-data-is-the-rms-controllers-raw-record
                             (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-outputs fq468-final-rms-raw-input-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-gamma-and-scale-produce-the-offered-raw-record
  (let* ((outs (fq468-outputs envs initst))
         (scale (+ 2 k))
         (offer (+ 4 k))
         (unit (fq468-final-rms-gain-pin 'unit-seen k outs))
         (coefficient (fq468-final-rms-gain-pin 'coefficient-seen k outs))
         (lane (fq468-final-rms-gain-pin 'lane-seen k outs)))
    (implies (and (fq468-final-rms-gain-clock k envs outs)
                  (fq468-final-rms-gain-clock scale envs outs)
                  (equal (fq468-final-rms-gain-pin 'phase-seen k outs) 11)
                  (unsigned-byte-p 8 lane) (unsigned-byte-p 16 unit) (unsigned-byte-p 10 coefficient)
                  (equal (fq468-final-rms-gain-pin 'multiplier-seen scale outs) 23930)
                  (equal (fq468-final-rms-gain-pin 'gammaexp-seen scale outs) 249)
                  (equal (fq468-final-rms-raw-input-pin 'service-live-seen offer outs) 1)
                  (lhprobe-constraintlist-overridemux-eval
                   (fq468-final-rms-raw-input-fsm-constraints) (nthcdr offer envs) (nthcdr offer outs))
                  (svex-envlists-ovtestsimilar (take 1 (nthcdr offer envs)) '(nil)))
             (and (equal (fq468-final-rms-raw-input-pin 'input-valid offer outs) 1)
                  (equal (fq468-final-rms-raw-input-pin 'input-row offer outs) lane)
                  (equal (fq468-final-rms-raw-input-pin 'input-raw offer outs)
                         (loghead 50 (* (logext 10 coefficient) (logext 16 unit) 23930)))
                  (equal (fq468-final-rms-raw-input-pin 'input-exponent offer outs) 222)
                  (equal (fq468-final-rms-raw-input-pin 'input-last offer outs) (if (equal lane 255) 1 0)))))
  :hints (("Goal"
           :use (fq468-final-gain-registers-the-selected-product
                 (:instance fq468-final-scale-registers-the-selected-raw-word (k (+ 2 k)))
                 (:instance fq468-final-rms-offers-the-selected-raw-word
                            (k (+ 4 k)) (lane (fq468-final-rms-gain-pin 'lane-seen k (fq468-outputs envs initst))))
                 (:instance fq468-final-gain-weight-product-fits
                            (unit (fq468-final-rms-gain-pin 'unit-seen k (fq468-outputs envs initst)))
                            (coefficient (fq468-final-rms-gain-pin 'coefficient-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-final-rms-gain-clock fq468-clock)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fq468-final-rms-gain-pin
                            fq468-final-rms-raw-input-pin nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p loghead logext fix))
           :do-not-induct t))
  :rule-classes nil)
