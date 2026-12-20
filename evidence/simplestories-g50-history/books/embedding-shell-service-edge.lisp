(in-package "SV")

(include-book "embedding-auth-service-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-arbiter-owner-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-queue-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-response-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-request-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The guarded wrapper instantiates both the service and arbiter with 227062 words.
(defconst *fq468-g50-model-service-aperture* 227062)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-shell-request-with-idle-layer-algebra
    :svtv fq468-model-arbiter-edge :svtv-spec fq468-model-arbiter-spec
    :input-vars () :spec-override-vars () :override-vars (count shell-address)
    :override-var-bindings ((terminal 0) (lock 1) (shell-request 1) (layer-request 0) (private-ready 1))
    :unsigned-byte-hyps t :output-vars (private-request private-address shell-request-ready)
    :hyp (and (< count 16) (< shell-address *fq468-g50-model-service-aperture*))
    :concl (and (equal private-request 1) (equal private-address shell-address) (equal shell-request-ready 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-request-drives-the-private-service-with-an-idle-layer
    :svtv-spec-thmname fq468-arbiter-shell-request-with-idle-layer-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-shell-response-with-head-owner-algebra
    :svtv fq468-model-arbiter-edge :svtv-spec fq468-model-arbiter-spec
    :input-vars () :spec-override-vars () :override-vars (count read-ptr owners fault payload)
    :override-var-bindings ((terminal 0) (response 1) (shell-ready 1))
    :unsigned-byte-hyps t :output-vars (response-ready shell-response shell-fault shell-data)
    :hyp (and (< 0 count) (not (logbitp read-ptr owners)))
    :concl (and (equal response-ready 1) (equal shell-response 1)
                (equal shell-fault fault) (equal shell-data payload))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-private-response-with-shell-owner-drives-the-shell-fifo
    :svtv-spec-thmname fq468-arbiter-shell-response-with-head-owner-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-model-arbiter-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-model-arbiter-edge-fsm-output-map))) (nth k outs)))

(defund fq468-model-service-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-service-edge-fsm-output-map))) (nth k outs)))

(defund fq468-shell-service-request-clock (k envs outs)
  (let ((address (fq468-q2-outgoing :request k outs))
        (owners (fq468-model-arbiter-pin 'count-seen k outs))
        (pending (fq468-model-service-pin 'count-seen k outs)))
    (and (fq468-clock (fq468-model-arbiter-edge-fsm-constraints) k envs outs)
         (fq468-clock (fq468-model-owner-edge-fsm-constraints) k envs outs)
         (fq468-clock (fq468-auth-service-edge-fsm-constraints) k envs outs)
         (equal (fq468-q2-pin :request 'pop-seen k outs) 1)
         (equal (fq468-model-arbiter-pin 'terminal-seen k outs) 0)
         (equal (fq468-model-arbiter-pin 'lock-seen k outs) 1)
         (equal (fq468-model-arbiter-pin 'shell-request-seen k outs) 1)
         (equal (fq468-model-arbiter-pin 'layer-request-seen k outs) 0)
         (equal (fq468-model-arbiter-pin 'private-ready-seen k outs) 1)
         (equal (fq468-model-service-pin 'lock-seen k outs) 1)
         (equal (fq468-model-service-pin 'fault-seen k outs) 0)
         (unsigned-byte-p 19 address) (< address *fq468-g50-model-service-aperture*)
         (unsigned-byte-p 5 owners) (< owners 16)
         (unsigned-byte-p 7 pending) (< pending 64)
         (unsigned-byte-p 1 (fq468-model-arbiter-pin 'response-seen k outs))
         (unsigned-byte-p 1 (fq468-model-arbiter-pin 'response-ready k outs)))))

(local (defthm fq468-shell-service-low-sample-has-no-override
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defthm fq468-g50-shell-queue-retirement-admits-the-address-and-owner-at-the-model-service
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-service-request-clock k envs outs)
             (and (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                  (equal (fq468-auth-request-write-pin 'address-seen k outs) (fq468-q2-outgoing :request k outs))
                  (equal (fq468-owner-pin 'push-seen k outs) 1)
                  (equal (fq468-owner-pin 'layer-seen k outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-shell-service-low-sample-has-no-override (samples (nthcdr k envs)))
                 (:instance fq468-g50-shell-request-drives-the-private-service-with-an-idle-layer (base-cycle k))
                 (:instance fq468-g50-auth-service-accepts-a-model-request-when-locked-and-ready (base-cycle k))
                 (:instance fq468-g50-model-owner-ring-follows-actual-memory-transfers (base-cycle k)))
           :in-theory (e/d (fq468-shell-service-request-clock fq468-outputs fq468-clock fq468-owner-pin
                            fq468-model-arbiter-pin fq468-model-service-pin fq468-auth-queue-control-pin
                            fq468-auth-request-write-pin fq468-q2-outgoing fq468-q2-pin fq468-q2-map
                            fq468-model-arbiter-edge-fsm-output-map fq468-model-owner-edge-fsm-output-map
                            fq468-auth-service-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            fq468-auth-request-write-fsm-output-map fq468-req-queue-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            unsigned-byte-p loghead))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-shell-service-response-clock (k envs outs)
  (let ((pending (fq468-q2-pin :response 'count-seen k outs)))
    (and (fq468-clock (fq468-model-arbiter-edge-fsm-constraints) k envs outs)
         (equal (fq468-model-arbiter-pin 'terminal-seen k outs) 0)
         (equal (fq468-model-service-pin 'response k outs) 1)
         (equal (fq468-auth-queue-control-pin 'retire-seen k outs) 1)
         (equal (fq468-model-arbiter-pin 'shell-ready-seen k outs) 1)
         (unsigned-byte-p 256 (fq468-model-service-pin 'response-data k outs))
         (unsigned-byte-p 1 (fq468-model-service-pin 'response-fault k outs))
         (unsigned-byte-p 2 pending) (< pending 2))))

(defthm fq468-g50-model-response-of-a-tracked-shell-request-enters-the-shell-fifo
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n (+ 2 k))))
    (implies (and (fq468-shell-service-request-clock k envs outs)
                  (fq468-owner-request-reaches-response-head n k envs outs)
                  (fq468-shell-service-response-clock end envs outs)
                  (fq468-q2-live-clock :response end envs outs)
                  (fq468-q2-physical-ring-ok :response end outs))
             (and (equal (fq468-q2-pin :response 'push-seen end outs) 1)
                  (equal (fq468-q2-incoming :response end outs)
                         (cons (fq468-model-service-pin 'response-fault end outs)
                               (fq468-model-service-pin 'response-data end outs))))))
  :hints (("Goal"
           :use (fq468-g50-shell-queue-retirement-admits-the-address-and-owner-at-the-model-service
                 fq468-g50-accepted-model-request-keeps-its-owner-at-the-response-head
                 (:instance fq468-g50-private-response-with-shell-owner-drives-the-shell-fifo
                   (base-cycle (fq468-after-clocks n (+ 2 k))))
                 (:instance fq468-shell-service-low-sample-has-no-override
                   (samples (nthcdr (fq468-after-clocks n (+ 2 k)) envs)))
                 (:instance fq468-q2-physical-control-step (kind :response) (k (fq468-after-clocks n (+ 2 k)))))
           :in-theory (e/d (fq468-shell-service-response-clock fq468-g50-owner-ring-ok
                            fq468-owner-ring-ok fq468-model-arbiter-pin fq468-model-service-pin
                            fq468-auth-queue-control-pin fq468-owner-pin fq468-outputs fq468-clock
                            fq468-q2-incoming fq468-q2-pin fq468-q2-map fq468-q2-push
                            fq468-model-arbiter-edge-fsm-output-map fq468-model-owner-edge-fsm-output-map
                            fq468-auth-service-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            fq468-rsp-queue-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            fq468-shell-service-request-clock fq468-owner-request-reaches-response-head
                            fq468-q2-live-clock fq468-q2-physical-ring-ok
                            fq468-after-clocks fq468-owner-rank-after logbitp unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)
