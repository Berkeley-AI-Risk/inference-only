(in-package "SV")

(include-book "projection-auth-metadata-delivery" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-owned-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-shell-service-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-projection-metadata-tracked-head-aliases
  (and (equal (fq468-auth-rom-pin 'head-seen k outs)
              (fq468-auth-request-head-pin 'head-seen k outs))
       (equal (fq468-auth-response-pin 'metadata-seen k outs)
              (fq468-auth-rom-pin 'read-enable-seen k outs))
       (equal (fq468-metadata-route-pin 'source-seen k outs)
              (fq468-auth-response-pin 'source k outs))
       (equal (fq468-metadata-route-pin 'transfer k outs)
              (fq468-auth-queue-control-pin 'retire-seen k outs))
       (equal (fq468-metadata-route-pin 'response-data k outs)
              (fq468-model-service-pin 'response-data k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-rom-pin fq468-auth-request-head-pin
                                    fq468-auth-response-pin fq468-metadata-route-pin
                                    fq468-auth-queue-control-pin fq468-model-service-pin
                                    fq468-auth-metadata-rom-fsm-output-map fq468-auth-request-head-fsm-output-map
                                    fq468-auth-response-source-edge-fsm-output-map
                                    fq468-auth-metadata-edge-fsm-output-map fq468-auth-service-edge-fsm-output-map
                                    fq468-auth-queue-control-fsm-output-map)))))

(local (defthm fq468-projection-dispatch-to-response-source
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n (+ 2 k))))
    (implies (and (fq468-first-projection-metadata-rom-request-clock k envs outs)
                  (fq468-auth-dispatch-to-response-head-window n k envs outs)
                  (fq468-metadata-retirement-is-ready retire envs outs))
             (fq468-metadata-service-takes-result retire envs outs)))
  :hints (("Goal"
           :use (fq468-g50-tracked-response-head-uses-the-dispatch-bank-and-metadata-flag
                 fq468-g50-first-projection-metadata-loads-the-pinned-model-word)
           :in-theory (e/d (fq468-metadata-retirement-is-ready fq468-metadata-service-takes-result
                            bitops::unsigned-byte-p-of-logapp bitops::logbitp-of-logapp-second)
                           (fq468-outputs fq468-after-clocks fq468-first-projection-metadata-rom-request-clock
                            fq468-clock fq468-auth-rom-pin fq468-auth-response-pin fq468-metadata-route-pin
                            fq468-auth-dispatch-to-response-head-window fq468-auth-expand-metadata
                            logapp logbitp unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-metadata-dispatch-sample-is-natural
  (implies (fq468-auth-admission-to-dispatch-window n k envs outs)
           (natp (fq468-after-clocks n (+ 2 k))))
  :hints (("Goal" :in-theory (e/d (fq468-auth-admission-to-dispatch-window fq468-auth-request-history-clock fq468-clock)
                                 (fq468-after-clocks fq468-auth-healthy-queue-clock fq468-auth-request-slot-clock
                                  fq468-auth-queue-control-pin fq468-auth-request-head-pin))))))

(local (defthm fq468-projection-metadata-retire-sample-uses-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-g50-ready-projection-metadata-retirement-has-no-service-fault
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-metadata-retirement-is-ready k envs outs)
             (equal (fq468-model-service-pin 'response-fault k outs) 0)))
  :hints (("Goal"
           :use ((:instance fq468-projection-metadata-retire-sample-uses-no-overrides
                    (samples (nthcdr k envs)))
                 (:instance fq468-g50-auth-service-fault-reaches-the-model-response (base-cycle k)))
           :in-theory (e/d (fq468-metadata-retirement-is-ready fq468-clock fq468-outputs
                            fq468-metadata-route-pin fq468-model-service-pin
                            fq468-auth-service-edge-fsm-output-map fq468-auth-metadata-edge-fsm-output-map
                            fq468-auth-metadata-edge-fsm-constraints fq468-auth-service-edge-fsm-constraints)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-admitted-projection-metadata-reaches-its-own-tagged-service-response
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-after-clocks n (+ 2 k)))
         (first (+ 2 dispatch))
         (retire (fq468-after-clocks stalls first))
         (address (fq468-auth-request-write-pin 'address-seen k outs)))
    (implies (and (fq468-auth-admission-to-dispatch-window n k envs outs)
                  (unsigned-byte-p 18 address)
                  (fq468-first-projection-metadata-rom-request-clock dispatch envs outs)
                  (fq468-metadata-latch-clock dispatch envs outs)
                  (fq468-auth-dispatch-to-response-head-window stalls dispatch envs outs)
                  (fq468-metadata-stall-window stalls first envs outs)
                  (fq468-metadata-retirement-is-ready retire envs outs))
             (and (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (equal (fq468-model-service-pin 'response-fault retire outs) 0)
                  (equal (fq468-model-service-pin 'response-data retire outs)
                         (nth (- address 211920) *fq468-pinned-projection-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-g50-tracked-admission-address-reaches-the-dispatch-register
                 (:instance fq468-projection-dispatch-to-response-source
                   (k (fq468-after-clocks n (+ 2 k))) (n stalls))
                 (:instance fq468-g50-loaded-projection-metadata-survives-to-the-service-transfer
                   (k (fq468-after-clocks n (+ 2 k))) (n stalls))
                 (:instance fq468-g50-ready-projection-metadata-retirement-has-no-service-fault
                   (k (fq468-after-clocks stalls (+ 2 (fq468-after-clocks n (+ 2 k)))))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-admission-to-dispatch-window
                               fq468-auth-dispatch-to-response-head-window fq468-auth-request-write-pin
                               fq468-first-projection-metadata-rom-request-clock fq468-metadata-latch-clock
                               fq468-metadata-stall-window fq468-metadata-retirement-is-ready
                               fq468-metadata-service-takes-result fq468-metadata-route-pin fq468-model-service-pin
                               fq468-auth-rom-pin fq468-auth-request-head-pin fq468-auth-queue-control-pin
                               nth unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
