(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The core still has individual operand and memory ports after the greedy
; reduction is replaced by the sampler. Decode their measured values with
; the existing core observer. Service and sampler events use their own ports.
(defund s03-core-effect-observation (pre post owner earlier-reads)
  (b* ((pc (s260-core-pin "pc" pre))
       (code (s260-core-pin "op" pre))
       (op (and (natp code) (nth code *s14-operation-order*)))
       (roles (and (natp pc) (cadr (nth pc *s260-mux-roles*))))
       (reads (s260-reorder-source-reads roles (s260-source-access-rows nil pre post)))
       (writes (s260-source-access-rows t pre post))
       (tape-writes (s260-tape-row t pre post))
       (core-writes (take (- (len writes) (len tape-writes)) writes))
       (classes (s260-issued-computation pre post))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) pre)))
       (args (and classes (s260-observed-args roles earlier-reads words op pre)))
       (target (and classes (s260-source-issue-target pc pre))))
    (mv (append (s260-effect-rows :read owner reads)
                (s260-issue-events classes owner op args target)
                (s260-effect-rows :write owner core-writes))
        reads
        tape-writes)))

(defund s03-observed-core-edge (prior pins owner earlier-reads)
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       ((mv core-pre core-post) (s03-core-effect-probe-pair env pre post))
       ((mv effects reads tape-writes) (s03-core-effect-observation core-pre core-post owner earlier-reads)))
    (mv next effects reads tape-writes)))

(local (defthm s03-the-core-measurement-decoders-preserve-each-event-count
  (and (equal (len (s260-reorder-source-reads roles reads)) (len reads))
       (equal (len (s260-effect-rows kind owner rows)) (len rows))
       (equal (len (s260-issue-events classes owner op args dst)) (len classes)))
  :hints (("Goal"
           :use (stories260k-rtl-source-observer-retains-every-enabled-read-and-reports-every-issued-engine)
           :in-theory (theory 'minimal-theory)))))

(defthmd s03-the-sampled-core-observer-measures-every-read-and-every-issued-engine
  (b* (((mv & effects reads tape-writes) (s03-observed-core-edge prior pins owner earlier-reads))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv pre post) (s03-core-effect-probe-pair env pre post))
       (writes (s260-source-access-rows t pre post)))
    (and (equal (len reads) (len (s260-source-access-rows nil pre post)))
         (equal tape-writes (s260-tape-row t pre post))
         (equal (len effects)
                (+ (len reads) (len (s260-issued-computation pre post))
                   (len (take (- (len writes) (len tape-writes)) writes))))))
  :hints (("Goal"
           :in-theory (e/d (s03-observed-core-edge s03-core-effect-observation)
                           (s03-work-edge s03-core-effect-probe-pair s260-issued-computation
                            s260-source-access-rows s260-tape-row
                            s260-observed-args s260-effect-rows s260-reorder-source-reads s260-issue-events
                            s260-source-issue-target (acl2::tau-system)))
           :do-not-induct t)))
