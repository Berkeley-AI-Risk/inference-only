(in-package "SV")

(include-book "projection-layer-auth-transport" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-model-retirement-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The ordinal counts all authenticated transfers, including those for the shell.
; The saved owner identifies the layer request at that same ordinal.
(defthm fq468-g50-layer-push-selects-its-authenticated-layer-request
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (admission (fq468-after-clocks a k))
         (dispatch (fq468-after-clocks d k)))
    (implies (and (natp n) (natp k)
                  (equal a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
                  (equal d (fq468-auth-transfer-offset 'dispatch-seen n k rank outs))
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-window n k envs outs)
                  (fq468-auth-healthy-queue-clock retire envs outs)
                  (fq468-layer-auth-response-clock retire envs outs)
                  (equal (fq468-layer-q2-pin :response 'push-seen retire outs) 1)
                  (fq468-layer-auth-request-clock admission envs outs))
             (and (< a d) (< d n)
                  (equal (fq468-auth-queue-control-pin 'admit-seen admission outs) 1)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen dispatch outs) 1)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (equal (fq468-layer-q2-pin :request 'pop-seen admission outs) 1)
                  (equal (fq468-auth-request-write-pin 'address-seen admission outs)
                         (fq468-layer-q2-outgoing :request admission outs))
                  (equal (fq468-layer-q2-incoming :response retire outs)
                         (cons (fq468-model-service-pin 'response-fault retire outs)
                               (fq468-model-service-pin 'response-data retire outs))))))
  :hints (("Goal"
           :use (fq468-g50-auth-retirement-selects-its-earlier-admission-and-dispatch
                 fq468-g50-authenticated-retirement-matches-the-admitted-owner
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-layer-request-pop-is-a-shared-auth-admission-with-its-address
                   (k (fq468-after-clocks a k)))
                 (:instance fq468-g50-layer-response-push-is-the-authenticated-word-for-the-head-owner
                   (k (fq468-after-clocks n k))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-transfer-count
                               fq468-auth-transfer-offset fq468-auth-healthy-queue-clock
                               fq468-auth-healthy-queue-window fq468-auth-queue-control-pin
                               fq468-g50-owner-ring-ok fq468-model-aligned-occupancy
                               fq468-model-alignment-window fq468-owner-request-reaches-response-head
                               fq468-owner-pin fq468-model-arbiter-pin fq468-model-service-pin
                               fq468-layer-auth-request-clock fq468-layer-auth-response-clock
                               fq468-layer-q2-pin fq468-layer-q2-incoming fq468-layer-q2-outgoing
                               fq468-auth-request-write-pin logbitp)
           :do-not-induct t))
  :rule-classes nil)
