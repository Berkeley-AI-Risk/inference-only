(in-package "SV")

(include-book "projection-layer-auth-ordinal" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-authenticated-model-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ordinal-transactions" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-complete-weight-bank" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-layer-authenticated-weight-return-window
  (n k a d bank epoch-clocks epoch-start fill-clocks post-clocks envs outs image)
  (let* ((retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (admission (fq468-after-clocks a k))
         (dispatch (fq468-after-clocks d k))
         (request-clocks (- (- d a) 1))
         (response-clocks (- (- n d) 1)))
    (and (natp n) (natp k)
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
         (fq468-layer-auth-request-clock admission envs outs)
         (fq468-auth-request-history-clock admission envs outs)
         (fq468-auth-request-head-agrees admission outs)
         (fq468-auth-request-history-window request-clocks (+ 2 admission) envs outs)
         (fq468-auth-request-history-clock dispatch envs outs)
         (fq468-auth-response-history-clock dispatch envs outs)
         (fq468-auth-response-history-window response-clocks (+ 2 dispatch) envs outs)
         (fq468-auth-response-history-clock retire envs outs)
         (fq468-weight-complete-bank-epoch bank request-clocks response-clocks epoch-clocks epoch-start
                                           fill-clocks post-clocks admission envs outs image))))

; Join the prior request, dispatch, and retirement on the same execution.
; The bank epoch supplies the image contents, and the owner history selects the layer.
(defthm fq468-g50-layer-response-enqueues-the-model-word-of-its-request
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (admission (fq468-after-clocks a k))
         (word (nth (fq468-layer-q2-outgoing :request admission outs) image)))
    (implies (fq468-layer-authenticated-weight-return-window n k a d bank epoch-clocks epoch-start fill-clocks
                                                              post-clocks envs outs image)
             (and (< a d) (< d n)
                  (equal (fq468-layer-q2-pin :request 'pop-seen admission outs) 1)
                  (unsigned-byte-p 256 word)
                  (equal (fq468-layer-q2-incoming :response retire outs) (cons 0 word)))))
  :hints
  (("Goal"
    :use (fq468-g50-layer-push-selects-its-authenticated-layer-request
          fq468-g50-auth-retirement-derives-the-ordered-transaction-windows
          (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
            (outs (fq468-outputs envs initst)))
          (:instance fq468-g50-complete-bank-epoch-builds-the-read-and-reply-window
            (admission (fq468-after-clocks a k))
            (dispatch-clocks (- (- d a) 1))
            (stalls (- (- n d) 1)))
          (:instance fq468-auth-queue-windows-complete-the-weight-bank-service-window
            (outs (fq468-outputs envs initst))
            (admission (fq468-after-clocks a k))
            (dispatch-clocks (- (- d a) 1))
            (stalls (- (- n d) 1))
            (allocation (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start (fq468-outputs envs initst)))
            (before-return
             (fq468-selected-bank-fill-offset
              fill-clocks (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start (fq468-outputs envs initst))
              (fq468-after-clocks a k) (fq468-outputs envs initst)))
            (tail-clocks
             (- (- fill-clocks (fq468-selected-bank-fill-offset
                                fill-clocks
                                (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start (fq468-outputs envs initst))
                                (fq468-after-clocks a k) (fq468-outputs envs initst))) 1)))
          (:instance fq468-g50-authenticated-weight-service-returns-the-addressed-model-word
            (admission (fq468-after-clocks a k))
            (dispatch-clocks (- (- d a) 1))
            (stalls (- (- n d) 1))
            (allocation (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start (fq468-outputs envs initst)))
            (before-return
             (fq468-selected-bank-fill-offset
              fill-clocks (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start (fq468-outputs envs initst))
              (fq468-after-clocks a k) (fq468-outputs envs initst)))
            (tail-clocks
             (- (- fill-clocks (fq468-selected-bank-fill-offset
                                fill-clocks
                                (fq468-selected-bank-allocation-clock bank epoch-clocks epoch-start (fq468-outputs envs initst))
                                (fq468-after-clocks a k) (fq468-outputs envs initst))) 1))))
    :in-theory (e/d (fq468-layer-authenticated-weight-return-window)
                    (fq468-outputs fq468-after-clocks fq468-auth-transfer-count fq468-auth-transfer-offset
                     fq468-auth-queue-control-pin fq468-g50-owner-ring-ok fq468-model-aligned-occupancy
                     fq468-model-alignment-window fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock
                     fq468-layer-auth-response-clock fq468-layer-auth-request-clock
                     fq468-auth-request-history-clock fq468-auth-request-head-agrees fq468-auth-request-history-window
                     fq468-auth-response-history-clock fq468-auth-response-history-window
                     fq468-auth-admission-to-dispatch-window fq468-auth-dispatch-to-response-head-window
                     fq468-weight-complete-bank-epoch fq468-weight-bank-read-and-reply-window fq468-weight-bank-service-window
                     fq468-selected-bank-allocation-clock fq468-selected-bank-fill-offset
                     fq468-auth-request-write-pin fq468-layer-q2-pin fq468-layer-q2-incoming fq468-layer-q2-outgoing
                     fq468-model-service-pin unsigned-byte-p nth))
    :do-not-induct t))
  :rule-classes nil)
