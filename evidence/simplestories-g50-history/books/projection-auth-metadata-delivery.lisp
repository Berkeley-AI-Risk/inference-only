(in-package "SV")

(include-book "projection-auth-metadata-rom-first" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-metadata-delivery" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; Relate the ROM register, retention register, and routed response on one trace.
(local (defthm fq468-projection-metadata-delivery-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-projection-metadata-route-has-no-override-at-its-single-sample
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-projection-metadata-data-and-valid-probes-agree
  (and (equal (fq468-auth-rom-pin 'data k outs) (fq468-metadata-latch-pin 'data-seen k outs))
       (equal (fq468-metadata-latch-pin 'next-data k outs)
              (fq468-metadata-latch-pin 'data-seen k outs))
       (equal (fq468-metadata-latch-pin 'next-valid k outs)
              (fq468-metadata-latch-pin 'valid-seen k outs))
       (equal (fq468-metadata-route-pin 'data-seen k outs)
              (fq468-metadata-latch-pin 'data-seen k outs))
       (equal (fq468-metadata-route-pin 'valid-seen k outs)
              (fq468-metadata-latch-pin 'valid-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-rom-pin fq468-metadata-latch-pin fq468-metadata-route-pin
                                    fq468-auth-metadata-rom-fsm-output-map
                                    fq468-auth-metadata-edge-fsm-output-map
                                    fq468-auth-metadata-retention-fsm-output-map)))))

(local (defthm fq468-projection-read-starts-a-live-metadata-latch
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-first-projection-metadata-rom-request-clock k envs outs)
                  (fq468-metadata-latch-clock k envs outs))
             (equal (fq468-metadata-latch-pin 'valid-seen (+ 2 k) outs) 1)))
  :hints (("Goal"
           :use (fq468-projection-metadata-delivery-phase-indices
                 fq468-g50-first-projection-metadata-loads-the-pinned-model-word
                 (:instance fq468-g50-admitted-metadata-load-starts-a-valid-response
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-first-projection-metadata-rom-request-clock fq468-auth-rom-pin
                            fq468-metadata-latch-clock fq468-metadata-latch-pin
                            fq468-auth-metadata-rom-fsm-output-map fq468-auth-metadata-retention-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-auth-expand-metadata logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-one-stall-retains-the-loaded-metadata-latch
  (let* ((outs (fq468-outputs envs initst))
         (data (fq468-metadata-latch-pin 'data-seen k outs)))
    (implies (and (fq468-metadata-stall-clock k envs outs)
                  (equal (fq468-metadata-latch-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 192 data))
             (and (equal (fq468-metadata-latch-pin 'valid-seen (+ 2 k) outs) 1)
                  (equal (fq468-metadata-latch-pin 'data-seen (+ 2 k) outs) data))))
  :hints (("Goal"
           :use (fq468-projection-metadata-delivery-phase-indices
                 (:instance fq468-g50-buffered-metadata-stays-valid-and-stable-until-retirement
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-metadata-stall-clock
                            fq468-metadata-latch-clock fq468-metadata-latch-pin
                            fq468-auth-metadata-retention-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-the-same-valid-latch-survives-the-metadata-stall-window
  (let* ((outs (fq468-outputs envs initst)) (end (fq468-after-clocks n k))
         (data (fq468-metadata-latch-pin 'data-seen k outs)))
    (implies (and (natp k) (fq468-metadata-stall-window n k envs outs)
                  (equal (fq468-metadata-latch-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 192 data))
             (and (equal (fq468-metadata-latch-pin 'valid-seen end outs) 1)
                  (equal (fq468-metadata-latch-pin 'data-seen end outs) data))))
  :hints (("Goal" :induct (fq468-metadata-stall-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-metadata-stall-window fq468-after-clocks)
                           (fq468-outputs fq468-metadata-latch-pin fq468-metadata-stall-clock
                            unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-projection-one-stall-retains-the-loaded-metadata-latch))
  :rule-classes nil))

(local (defthm fq468-projection-a-taken-metadata-response-forwards-the-valid-latch
  (let* ((outs (fq468-outputs envs initst))
         (data (fq468-metadata-latch-pin 'data-seen k outs)))
    (implies (and (fq468-metadata-service-takes-result k envs outs)
                  (equal (fq468-metadata-latch-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 192 data))
             (and (equal (fq468-metadata-route-pin 'transfer k outs) 1)
                  (equal (fq468-metadata-route-pin 'response-data k outs)
                         (fq468-auth-expand-metadata 8 data)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-metadata-owner-routes-the-expanded-rom-record (base-cycle k))
                 (:instance fq468-projection-metadata-route-has-no-override-at-its-single-sample
                    (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-metadata-service-takes-result
                            fq468-metadata-route-pin fq468-metadata-latch-pin
                            fq468-auth-metadata-edge-fsm-output-map fq468-auth-metadata-retention-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-auth-expand-metadata logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-physical-metadata-cell-has-192-bits
  (unsigned-byte-p 192 (fq468-auth-metadata-cell address))
  :hints (("Goal" :in-theory (union-theories
                              (theory 'minimal-theory)
                              '(fq468-auth-metadata-cell bitops::unsigned-byte-p-of-loghead
                                (:executable-counterpart nfix)))))
  :rule-classes nil))

(defthm fq468-g50-loaded-projection-metadata-survives-to-the-service-transfer
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-auth-rom-pin 'head-seen k outs))
         (first (+ 2 k))
         (retire (fq468-after-clocks n first)))
    (implies (and (natp k) (fq468-first-projection-metadata-rom-request-clock k envs outs)
                  (fq468-metadata-latch-clock k envs outs)
                  (fq468-metadata-stall-window n first envs outs)
                  (fq468-metadata-service-takes-result retire envs outs))
             (and (equal (fq468-metadata-route-pin 'transfer retire outs) 1)
                  (equal (fq468-metadata-route-pin 'response-data retire outs)
                         (nth (- head 211920) *fq468-pinned-projection-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-projection-read-starts-a-live-metadata-latch
                 fq468-g50-first-projection-metadata-loads-the-pinned-model-word
                 (:instance fq468-projection-physical-metadata-cell-has-192-bits
                   (address (- (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)) 211920)))
                 (:instance fq468-projection-the-same-valid-latch-survives-the-metadata-stall-window
                   (k (+ 2 k)))
                 (:instance fq468-projection-a-taken-metadata-response-forwards-the-valid-latch
                   (k (fq468-after-clocks n (+ 2 k)))))
           :in-theory (disable fq468-outputs fq468-first-projection-metadata-rom-request-clock
                               fq468-auth-rom-pin fq468-metadata-latch-clock fq468-metadata-latch-pin
                               fq468-metadata-route-pin fq468-metadata-stall-window fq468-after-clocks
                               fq468-metadata-service-takes-result fq468-auth-metadata-cell
                               unsigned-byte-p fq468-auth-expand-metadata nth)
           :do-not-induct t))
  :rule-classes nil)
