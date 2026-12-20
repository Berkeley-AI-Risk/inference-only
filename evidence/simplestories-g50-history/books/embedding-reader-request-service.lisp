(in-package "SV")

(include-book "embedding-reader-service-response"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-request-only-handshake-algebra
    :svtv fq468-embedding-memory-edge :svtv-spec fq468-embedding-memory-spec
    :input-vars () :spec-override-vars () :override-vars (req-address)
    :override-var-bindings ((owner 1) (req-valid 1) (queue-ready 1))
    :unsigned-byte-hyps t
    :output-vars (queue-req-valid queue-req-address reader-req-ready)
    :concl (and (equal queue-req-valid 1) (equal queue-req-address req-address)
                (equal reader-req-ready 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-owned-embedding-request-drives-the-shell-fifo
    :svtv-spec-thmname fq468-embedding-request-only-handshake-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-embedding-reader-request-clock (k envs outs)
  (and (fq468-clock (fq468-embedding-memory-edge-fsm-constraints) k envs outs)
       (fq468-q2-live-clock :request k envs outs)
       (fq468-q2-physical-ring-ok :request k outs)
       (< (fq468-q2-pin :request 'count-seen k outs) 2)
       (equal (fq468-embedding-memory-pin 'owner-seen k outs) 1)
       (equal (fq468-embedding-memory-pin 'req-valid-seen k outs) 1)
       (equal (fq468-embedding-memory-pin 'queue-ready-seen k outs) 1)
       (unsigned-byte-p 19 (fq468-embedding-memory-pin 'req-address-seen k outs))))

(local (defthm fq468-embedding-request-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-embedding-request-uses-an-unforced-low-sample
  (implies (fq468-embedding-reader-request-clock k envs outs)
           (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))
  :hints (("Goal"
           :use ((:instance fq468-embedding-request-sample-has-no-overrides (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-embedding-reader-request-clock fq468-clock)
                           ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-q2-live-clock fq468-q2-physical-ring-ok nth nthcdr take))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-accepted-owned-embedding-request-enters-the-shell-fifo
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-embedding-reader-request-clock k envs outs)
             (and (equal (fq468-embedding-memory-pin 'reader-req-ready k outs) 1)
                  (equal (fq468-q2-pin :request 'push-seen k outs) 1)
                  (equal (fq468-q2-incoming :request k outs)
                         (fq468-embedding-memory-pin 'req-address-seen k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-owned-embedding-request-drives-the-shell-fifo (base-cycle k))
                 (:instance fq468-embedding-request-uses-an-unforced-low-sample
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-q2-physical-control-step (kind :request)))
           :in-theory (e/d (fq468-embedding-reader-request-clock fq468-embedding-memory-pin fq468-q2-incoming
                            fq468-q2-pin fq468-q2-map fq468-q2-push fq468-outputs fq468-clock
                            fq468-embedding-memory-edge-fsm-output-map fq468-req-queue-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-q2-live-clock fq468-q2-physical-ring-ok unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-tracked-embedding-request-reaches-the-model-service-with-its-address
  (let* ((outs (fq468-outputs envs initst))
         (admit (fq468-after-clocks n (+ 2 k))))
    (implies (and (fq468-embedding-reader-request-clock k envs outs)
                  (fq468-q2-admitted-record-retires :request n k envs outs)
                  (fq468-shell-service-request-clock admit envs outs))
             (and (equal (fq468-auth-queue-control-pin 'admit-seen admit outs) 1)
                  (equal (fq468-owner-pin 'push-seen admit outs) 1)
                  (equal (fq468-owner-pin 'layer-seen admit outs) 0)
                  (equal (fq468-auth-request-write-pin 'address-seen admit outs)
                         (fq468-embedding-memory-pin 'req-address-seen k outs)))))
  :hints (("Goal"
           :use (fq468-g50-accepted-owned-embedding-request-enters-the-shell-fifo
                 (:instance fq468-g50-shell-fifo-retirement-keeps-the-tracked-admitted-record (kind :request))
                 (:instance fq468-g50-shell-queue-retirement-admits-the-address-and-owner-at-the-model-service
                   (k (fq468-after-clocks n (+ 2 k)))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-embedding-reader-request-clock
                               fq468-embedding-memory-pin fq468-q2-admitted-record-retires
                               fq468-q2-incoming fq468-q2-outgoing fq468-shell-service-request-clock
                               fq468-auth-queue-control-pin fq468-owner-pin fq468-auth-request-write-pin)
           :do-not-induct t))
  :rule-classes nil)
