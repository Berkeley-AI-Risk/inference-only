(in-package "SV")

(include-book "projection-layer-auth-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-layer-queue-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-shell-service-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-layer-auth-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-layer-auth-edge-fsm-output-map))) (nth k outs)))

(defund fq468-layer-auth-request-clock (k envs outs)
  (and (fq468-clock (fq468-layer-auth-edge-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'clear-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'term-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'lock-seen k outs))
       (unsigned-byte-p 5 (fq468-layer-auth-pin 'owners-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'shell-seen k outs))
       (unsigned-byte-p 19 (fq468-layer-auth-pin 'sw-seen k outs))
       (unsigned-byte-p 2 (fq468-layer-auth-pin 'req-seen k outs))
       (<= (fq468-layer-auth-pin 'req-seen k outs) 2)
       (unsigned-byte-p 19 (fq468-layer-auth-pin 'lw-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'ready-seen k outs))))

(defund fq468-layer-auth-response-clock (k envs outs)
  (and (fq468-clock (fq468-layer-auth-edge-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'term-seen k outs))
       (unsigned-byte-p 5 (fq468-layer-auth-pin 'owners-seen k outs))
       (unsigned-byte-p 4 (fq468-layer-auth-pin 'head-seen k outs))
       (unsigned-byte-p 16 (fq468-layer-auth-pin 'bits-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'sr-seen k outs))
       (unsigned-byte-p 2 (fq468-layer-auth-pin 'rsp-seen k outs))
       (<= (fq468-layer-auth-pin 'rsp-seen k outs) 2)
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'valid-seen k outs))
       (unsigned-byte-p 256 (fq468-layer-auth-pin 'word-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-auth-pin 'fault-seen k outs))))

(local (defthm fq468-layer-auth-low-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defthm fq468-g50-layer-request-pop-is-a-shared-auth-admission-with-its-address
  (let* ((outs (fq468-outputs envs initst))
         (admit (fq468-auth-queue-control-pin 'admit-seen k outs))
         (layer (fq468-owner-pin 'layer-seen k outs))
         (pop (fq468-layer-q2-pin :request 'pop-seen k outs)))
    (implies (fq468-layer-auth-request-clock k envs outs)
             (and (equal (fq468-owner-pin 'push-seen k outs) admit)
                  (equal pop (if (and (equal admit 1) (equal layer 1)) 1 0))
                  (implies (equal pop 1)
                           (equal (fq468-auth-request-write-pin 'address-seen k outs)
                                  (fq468-layer-q2-outgoing :request k outs))))))
  :hints (("Goal"
           :use ((:instance fq468-layer-auth-low-sample-has-no-overrides (samples (nthcdr k envs)))
                 (:instance fq468-g50-authenticated-layer-admission-is-the-actual-request-pop (base-cycle k)))
           :in-theory (e/d (fq468-layer-auth-request-clock fq468-layer-auth-pin fq468-outputs fq468-clock
                            fq468-owner-pin fq468-auth-queue-control-pin
                            fq468-auth-request-write-pin fq468-layer-q2-outgoing fq468-layer-q2-pin fq468-layer-q2-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-layer-response-push-is-the-authenticated-word-for-the-head-owner
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs))
         (owners (fq468-owner-pin 'count-seen k outs))
         (head-layer (logbitp (fq468-owner-pin 'read-seen k outs) (fq468-owner-pin 'owners-seen k outs)))
         (push (fq468-layer-q2-pin :response 'push-seen k outs)))
    (implies (fq468-layer-auth-response-clock k envs outs)
             (and (equal push
                         (if (and (equal retire 1) (equal (fq468-model-arbiter-pin 'terminal-seen k outs) 0)
                                  (< 0 owners) head-layer)
                             1 0))
                  (implies (equal push 1)
                           (equal (fq468-layer-q2-incoming :response k outs)
                                  (cons (fq468-model-service-pin 'response-fault k outs)
                                        (fq468-model-service-pin 'response-data k outs)))))))
  :hints (("Goal"
           :use ((:instance fq468-layer-auth-low-sample-has-no-overrides (samples (nthcdr k envs)))
                 (:instance fq468-g50-layer-response-push-selects-the-authenticated-retirement (base-cycle k)))
           :in-theory (e/d (fq468-layer-auth-response-clock fq468-layer-auth-pin fq468-outputs fq468-clock
                            fq468-owner-pin fq468-auth-queue-control-pin
                            fq468-model-arbiter-pin fq468-model-service-pin
                            fq468-layer-q2-incoming fq468-layer-q2-pin fq468-layer-q2-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            logbitp svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)
