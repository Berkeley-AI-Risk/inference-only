(in-package "SV")

(include-book "final-rms-divider-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-model-gain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-lane-math" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-selector" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-g50-final-rms-divider-offer-window (read envs outs)
  (let ((request (+ 2 read))
        (gain (+ 62 read))
        (scale (+ 64 read))
        (offer (+ 66 read)))
    (and (fqdj-window 28 (+ 2 request) envs outs)
         (fqdf-health (+ 58 request) envs outs)
         (fq468-g50-final-rms-gamma-hold-window 31 request envs outs)
         (fq468-final-rms-gain-clock gain envs outs)
         (fq468-final-rms-gain-clock scale envs outs)
         (fq468-g50-final-rms-raw-offer-clock offer envs outs))))

(local
 (defthm fq468-final-rms-divider-output-drives-the-gain-observations
   (and (equal (fq468-final-rms-gain-pin 'unit-seen k outs) (fqdf-p 'normed-seen k outs))
        (equal (fq468-final-rms-gain-pin 'phase-seen k outs) (fqdf-p 'phase-seen k outs))
        (equal (fq468-final-rms-gain-pin 'lane-seen k outs) (fqdf-p 'idx-seen k outs)))
   :hints (("Goal" :in-theory (enable fq468-final-rms-gain-pin fqdf-p)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-divider-observes-the-authenticated-gamma-registers
   (equal (fq468-g50-final-rms-gamma-fields k outs)
          (list (fqdf-p 'coef-seen k outs)
                (fqdf-p 'mult-seen k outs)
                (fqdf-p 'texp-seen k outs)))
   :hints (("Goal" :in-theory (enable fq468-g50-final-rms-gamma-fields fq468-g50-final-rms-gamma-pin fqdf-p)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-divider-observes-the-retained-selector
   (equal (fqdf-p 'sel-seen k outs) (fq468-g50-final-rms-ingress-pin 'sel-seen k outs))
   :hints (("Goal" :in-theory (enable fqdf-p fq468-g50-final-rms-ingress-pin)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-gamma-read-qualifies-the-divider-request
  (let* ((outs (fq468-outputs envs initst))
         (request (+ 2 read)))
    (implies (and (fq468-g50-final-rms-gamma-request read lane image envs outs)
                  (fq468-g50-final-rms-selector-clock read envs outs))
             (fqdf-gamma request outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-gamma-request-loads-the-model-fields (k read))
                 (:instance fq468-g50-final-rms-selector-survives-one-active-clock (k read))
                 (:instance fq468-final-rms-divider-observes-the-retained-selector
                            (k (+ 2 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-divider-observes-the-authenticated-gamma-registers
                            (k (+ 2 read)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fqdf-gamma fq468-g50-final-rms-gamma-request)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fqdf-p
                            fq468-g50-final-rms-selector-clock fq468-g50-final-rms-ingress-pin
                            fq468-g50-final-rms-gamma-fields fq468-g50-final-rms-gamma-memory-at fq468-clock
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar nthcdr take
                            acl2::fq468-final-rms-gamma acl2::ssv-bits unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-normalized-unit-word-fits-the-physical-register
   (unsigned-byte-p 16 (fq468-final-rms-unit-word word root))
   :hints (("Goal" :in-theory (enable fq468-final-rms-unit-word)))))

(defthm fq468-g50-final-rms-divider-and-detached-gamma-produce-the-raw-lane
  (let* ((outs (fq468-outputs envs initst))
         (request (+ 2 read))
         (offer (+ 66 read))
         (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
         (multiplier (acl2::ssv-meta-multiplier (acl2::fq468-final-rms-metadata image) 0))
         (unit (fq468-final-rms-unit-word word root)))
    (implies (and (fq468-g50-final-rms-gamma-request read lane image envs outs)
                  (fqdf-start request lane word root envs outs)
                  (fq468-g50-final-rms-divider-offer-window read envs outs))
             (and (equal (fq468-final-rms-raw-input-pin 'input-valid offer outs) 1)
                  (equal (fq468-final-rms-raw-input-pin 'input-row offer outs) lane)
                  (equal (fq468-final-rms-raw-input-pin 'input-raw offer outs)
                         (loghead 50 (* (logext 10 coefficient) (logext 16 unit) multiplier)))
                  (equal (logext 8 (fq468-final-rms-raw-input-pin 'input-exponent offer outs))
                         (acl2::fq468-final-rms-source-exponent image))
                  (equal (fq468-final-rms-raw-input-pin 'input-last offer outs)
                         (if (equal lane 255) 1 0)))))
  :hints (("Goal"
           :use ((:instance fqdj-selected-response-is-stored-clipped-for-the-gamma-multiply
                            (k (+ 2 read)) (den root))
                 (:instance fq468-final-rms-divider-output-drives-the-gain-observations
                            (k (+ 62 read)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-rms-model-gamma-scales-the-actual-normalized-unit
                            (read-phase read) (n 30)))
           :in-theory (e/d (fq468-g50-final-rms-divider-offer-window fq468-final-rms-unit-word)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm
                            fq468-g50-final-rms-gamma-request fq468-g50-final-rms-gamma-hold-window
                            fq468-final-rms-gain-clock fq468-g50-final-rms-raw-offer-clock
                            fq468-final-rms-gain-pin fq468-final-rms-raw-input-pin
                            fqdf-start fqdf-health fqdf-p fqdj-window fqdf-reply
                            acl2::fq468-final-rms-gamma acl2::fq468-final-rms-metadata
                            acl2::fq468-final-rms-source-exponent acl2::ssv-bits
                            acl2::ssv-meta-multiplier acl2::ssv-rne-div loghead logext ash))
           :do-not-induct t))
  :rule-classes nil)
