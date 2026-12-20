(in-package "SV")

(include-book "terminal-final-rms-gamma-retention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-gain-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-g50-final-rms-gamma-request (k lane image envs outs)
  (and (fq468-clock (fq468-terminal-final-rms-gamma-port-fsm-constraints) k envs outs)
       (lhprobe-constraintlist-overridemux-eval (fq468-final-rms-input-edge-fsm-constraints)
                                               (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
       (equal (fq468-g50-final-rms-ingress-pin 'phase-seen k outs) 8)
       (equal (fq468-g50-final-rms-ingress-pin 'sel-seen k outs) 12)
       (equal (fq468-g50-final-rms-ingress-pin 'lane-seen k outs) lane)
       (unsigned-byte-p 8 lane)
       (equal (fq468-g50-final-rms-gamma-memory-at k envs) *fq468-rms-gamma-memory*)
       (equal (acl2::fq468-final-rms-gamma image) *fq468-model-final-rms-gamma*)
       (equal (acl2::fq468-final-rms-metadata image) *fq468-model-final-rms-metadata*)))

(local
 (defthm fq468-final-rms-image-gamma-field-fits-the-dsp-port
   (unsigned-byte-p 10 (acl2::ssv-bits gamma offset 10))
   :hints (("Goal" :in-theory (enable acl2::ssv-bits bitops::unsigned-byte-p-of-logand-2)))))

(local
 (defthm fq468-final-rms-pinned-metadata-provides-the-detached-scale
   (and (equal (acl2::ssv-meta-multiplier *fq468-model-final-rms-metadata* 0) 23930)
        (equal (acl2::ssv-bits *fq468-model-final-rms-metadata* 0 8) 249)
        (equal (- (acl2::ssv-meta-exponent *fq468-model-final-rms-metadata* 0) 27) (logext 8 222)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-gamma-request-loads-the-model-fields
  (let* ((outs (fq468-outputs envs initst))
         (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
         (metadata (acl2::fq468-final-rms-metadata image)))
    (implies (fq468-g50-final-rms-gamma-request k lane image envs outs)
             (and (natp k) (unsigned-byte-p 8 lane) (unsigned-byte-p 10 coefficient)
                  (not (equal coefficient 512))
                  (equal (fq468-g50-final-rms-gamma-fields (+ 2 k) outs)
                         (list coefficient 23930 249))
                  (equal (acl2::ssv-meta-multiplier metadata 0) 23930)
                  (equal (acl2::fq468-final-rms-source-exponent image) (logext 8 222)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-lane-read-latches-the-modeled-detached-gamma
                 fq468-final-rms-pinned-metadata-provides-the-detached-scale)
           :in-theory (e/d (fq468-g50-final-rms-gamma-request fq468-g50-final-rms-gamma-fields
                            fq468-clock acl2::fq468-final-rms-source-exponent)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-gamma-pin
                            fq468-g50-final-rms-ingress-pin fq468-g50-final-rms-gamma-memory-at
                            acl2::fq468-final-rms-gamma acl2::fq468-final-rms-metadata
                            acl2::ssv-bits acl2::ssv-meta-multiplier acl2::ssv-meta-exponent
                            logext nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-earlier-prefix-of-a-gamma-hold-window
   (implies (and (natp n) (fq468-g50-final-rms-gamma-hold-window (+ 1 n) k envs outs))
            (fq468-g50-final-rms-gamma-hold-window n k envs outs))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-gamma-hold-window n k envs outs)
            :in-theory (disable fq468-g50-final-rms-gamma-no-read)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :expand ((fq468-g50-final-rms-gamma-hold-window (+ 1 n) k envs outs))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-model-gamma-feeds-the-gain-registers
   (equal (fq468-g50-final-rms-gamma-fields k outs)
          (list (fq468-final-rms-gain-pin 'coefficient-seen k outs)
                (fq468-final-rms-gain-pin 'multiplier-seen k outs)
                (fq468-final-rms-gain-pin 'gammaexp-seen k outs)))
   :hints (("Goal" :in-theory (enable fq468-g50-final-rms-gamma-fields fq468-g50-final-rms-gamma-pin
                                      fq468-final-rms-gain-pin)))
   :rule-classes nil))

(defund fq468-g50-final-rms-raw-offer-clock (k envs outs)
  (and (equal (fq468-final-rms-raw-input-pin 'service-live-seen k outs) 1)
       (lhprobe-constraintlist-overridemux-eval (fq468-final-rms-raw-input-fsm-constraints)
                                               (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(defthm fq468-g50-final-rms-model-gamma-scales-the-actual-normalized-unit
  (let* ((outs (fq468-outputs envs initst))
         (gain (+ 2 read-phase (* 2 n)))
         (scale (+ 2 gain))
         (offer (+ 4 gain))
         (unit (fq468-final-rms-gain-pin 'unit-seen gain outs))
         (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
         (multiplier (acl2::ssv-meta-multiplier (acl2::fq468-final-rms-metadata image) 0)))
    (implies (and (natp n)
                  (fq468-g50-final-rms-gamma-request read-phase lane image envs outs)
                  (fq468-g50-final-rms-gamma-hold-window (+ 1 n) (+ 2 read-phase) envs outs)
                  (fq468-final-rms-gain-clock gain envs outs)
                  (fq468-final-rms-gain-clock scale envs outs)
                  (equal (fq468-final-rms-gain-pin 'phase-seen gain outs) 11)
                  (equal (fq468-final-rms-gain-pin 'lane-seen gain outs) lane)
                  (unsigned-byte-p 16 unit)
                  (fq468-g50-final-rms-raw-offer-clock offer envs outs))
             (and (equal (fq468-final-rms-raw-input-pin 'input-valid offer outs) 1)
                  (equal (fq468-final-rms-raw-input-pin 'input-row offer outs) lane)
                  (equal (fq468-final-rms-raw-input-pin 'input-raw offer outs)
                         (loghead 50 (* (logext 10 coefficient) (logext 16 unit) multiplier)))
                  (equal (logext 8 (fq468-final-rms-raw-input-pin 'input-exponent offer outs))
                         (acl2::fq468-final-rms-source-exponent image))
                  (equal (fq468-final-rms-raw-input-pin 'input-last offer outs)
                         (if (equal lane 255) 1 0)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-gamma-request-loads-the-model-fields (k read-phase))
                 (:instance fq468-final-rms-earlier-prefix-of-a-gamma-hold-window
                            (k (+ 2 read-phase)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-rms-gamma-stays-resident-through-a-finite-no-read-window
                            (k (+ 2 read-phase))
                            (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
                            (multiplier 23930) (exponent 249))
                 (:instance fq468-g50-final-rms-gamma-stays-resident-through-a-finite-no-read-window
                            (k (+ 2 read-phase)) (n (+ 1 n))
                            (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
                            (multiplier 23930) (exponent 249))
                 (:instance fq468-final-rms-model-gamma-feeds-the-gain-registers
                            (k (+ 2 read-phase (* 2 n))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-model-gamma-feeds-the-gain-registers
                            (k (+ 4 read-phase (* 2 n))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-gamma-and-scale-produce-the-offered-raw-record
                            (k (+ 2 read-phase (* 2 n)))))
           :in-theory (e/d (fq468-g50-final-rms-raw-offer-clock)
                           (fsm-eval g50-candidate-board-fsm fq468-outputs
                            fq468-g50-final-rms-gamma-request fq468-g50-final-rms-gamma-fields
                            fq468-g50-final-rms-gamma-hold-window fq468-final-rms-gain-clock
                            fq468-final-rms-gain-pin fq468-final-rms-raw-input-pin
                            acl2::fq468-final-rms-gamma acl2::fq468-final-rms-metadata
                            acl2::fq468-final-rms-source-exponent acl2::ssv-bits acl2::ssv-meta-multiplier
                            loghead logext unsigned-byte-p nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
