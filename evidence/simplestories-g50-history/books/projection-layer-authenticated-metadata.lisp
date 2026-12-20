(in-package "SV")

(include-book "projection-auth-owned-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-layer-auth-response-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-qualified-layer-response-service-word-has-256-bits
  (implies (fq468-layer-auth-response-clock k envs outs)
           (unsigned-byte-p 256 (fq468-model-service-pin 'response-data k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-layer-auth-response-clock fq468-layer-auth-pin fq468-model-service-pin
                                   fq468-layer-auth-edge-fsm-output-map fq468-auth-service-edge-fsm-output-map)
                                  (fq468-clock lhs-eval-zx nth unsigned-byte-p))))))

(defund fq468-layer-authenticated-metadata-return-window (n k a d envs outs)
  (let* ((retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (admission (fq468-after-clocks a k))
         (dispatch (fq468-after-clocks d k))
         (request-clocks (- (- d a) 1))
         (stalls (- (- n d) 1)))
    (and (natp n)
         (fq468-model-auth-empty-anchor k outs)
         (equal a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
         (equal d (fq468-auth-transfer-offset 'dispatch-seen n k rank outs))
         (fq468-model-alignment-window n k envs outs)
         (fq468-auth-healthy-queue-clock retire envs outs)
         (fq468-layer-auth-response-clock retire envs outs)
         (equal (fq468-layer-q2-pin :response 'push-seen retire outs) 1)
         (fq468-layer-auth-request-clock admission envs outs)
         (fq468-auth-request-history-clock admission envs outs)
         (fq468-auth-request-head-agrees admission outs)
         (unsigned-byte-p 18 (fq468-auth-request-write-pin 'address-seen admission outs))
         (fq468-auth-request-history-window request-clocks (+ 2 admission) envs outs)
         (fq468-auth-request-history-clock dispatch envs outs)
         (fq468-auth-response-history-clock dispatch envs outs)
         (fq468-auth-response-history-window stalls (+ 2 dispatch) envs outs)
         (fq468-auth-response-history-clock retire envs outs)
         (fq468-first-projection-metadata-rom-request-clock dispatch envs outs)
         (fq468-metadata-latch-clock dispatch envs outs)
         (fq468-metadata-stall-window stalls (+ 2 dispatch) envs outs)
         (fq468-metadata-retirement-is-ready retire envs outs))))

(defthm fq468-g50-layer-response-enqueues-the-pinned-metadata-of-its-request
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (admission (fq468-after-clocks a k))
         (address (fq468-layer-q2-outgoing :request admission outs))
         (word (nth (- address 211920) *fq468-pinned-projection-metadata-words*)))
    (implies (fq468-layer-authenticated-metadata-return-window n k a d envs outs)
             (and (< a d) (< d n)
                  (equal (fq468-layer-q2-pin :request 'pop-seen admission outs) 1)
                  (unsigned-byte-p 256 word)
                  (equal (fq468-layer-q2-incoming :response retire outs) (cons 0 word)))))
  :hints (("Goal"
           :use (fq468-g50-layer-push-selects-its-authenticated-layer-request
                 fq468-g50-auth-retirement-derives-the-ordered-transaction-windows
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-admitted-projection-metadata-reaches-its-own-tagged-service-response
                   (k (fq468-after-clocks a k)) (n (- (- d a) 1)) (stalls (- (- n d) 1))))
           :in-theory (e/d (fq468-layer-authenticated-metadata-return-window fq468-model-auth-empty-anchor)
                           (fq468-outputs fq468-after-clocks fq468-auth-transfer-count fq468-auth-transfer-offset
                            fq468-auth-queue-control-pin fq468-g50-owner-ring-ok fq468-model-aligned-occupancy
                            fq468-model-alignment-window fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock
                            fq468-layer-auth-response-clock fq468-layer-auth-request-clock
                            fq468-auth-request-history-clock fq468-auth-request-head-agrees fq468-auth-request-history-window
                            fq468-auth-response-history-clock fq468-auth-response-history-window
                            fq468-auth-admission-to-dispatch-window fq468-auth-dispatch-to-response-head-window
                            fq468-first-projection-metadata-rom-request-clock fq468-metadata-latch-clock
                            fq468-metadata-stall-window fq468-metadata-retirement-is-ready
                            fq468-auth-request-write-pin fq468-layer-q2-pin fq468-layer-q2-incoming fq468-layer-q2-outgoing
                            fq468-model-service-pin unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil)
