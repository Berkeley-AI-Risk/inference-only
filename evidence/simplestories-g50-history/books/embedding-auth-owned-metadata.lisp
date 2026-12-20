(in-package "SV")

(include-book "embedding-auth-admitted-metadata"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-response-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-auth-dispatch-to-response-head-window (n k envs outs)
  (let ((first (+ 2 k))
        (rank (- (fq468-auth-queue-control-pin 'rsp-count-seen k outs)
                 (fq468-auth-queue-control-pin 'retire-seen k outs))))
    (and (fq468-auth-response-history-clock k envs outs)
         (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1)
         (fq468-auth-response-survives n first rank envs outs)
         (equal (fq468-auth-response-rank-after n first rank outs) 0)
         (fq468-auth-response-history-clock (fq468-after-clocks n first) envs outs))))

(defthm fq468-g50-tracked-response-head-uses-the-dispatch-bank-and-metadata-flag
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n (+ 2 k))))
    (implies (fq468-auth-dispatch-to-response-head-window n k envs outs)
             (equal (fq468-auth-response-pin 'source end outs)
                    (logapp 2 (fq468-auth-response-pin 'bank-seen k outs)
                              (fq468-auth-response-pin 'metadata-seen k outs)))))
  :hints (("Goal"
           :use fq468-g50-a-tracked-dispatch-selects-its-own-response-source-at-the-head
           :in-theory (e/d (fq468-auth-dispatch-to-response-head-window)
                           (fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin fq468-auth-response-pin
                            fq468-auth-response-history-clock fq468-auth-response-survives
                            fq468-auth-response-rank-after logapp))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-auth-metadata-read-and-selection-probes-match-the-queue
  (and (equal (fq468-auth-response-pin 'metadata-seen k outs) (fq468-auth-rom-pin 'read-enable-seen k outs))
       (equal (fq468-metadata-route-pin 'source-seen k outs) (fq468-auth-response-pin 'source k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-response-pin fq468-auth-rom-pin fq468-metadata-route-pin
                                    fq468-auth-response-source-edge-fsm-output-map
                                    fq468-auth-metadata-rom-fsm-output-map
                                    fq468-auth-metadata-edge-fsm-output-map)))))

(defund fq468-metadata-retirement-is-ready (k envs outs)
  (let ((pending (fq468-metadata-route-pin 'pending-seen k outs)))
    (and (fq468-clock (fq468-auth-metadata-edge-fsm-constraints) k envs outs)
         (equal (fq468-metadata-route-pin 'lock-seen k outs) 1)
         (equal (fq468-metadata-route-pin 'fault-seen k outs) 0)
         (unsigned-byte-p 6 pending) (< 0 pending)
         (equal (fq468-metadata-route-pin 'ready-seen k outs) 1))))

(local (defthm fq468-a-tracked-metadata-dispatch-provides-the-retirement-source
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n (+ 2 k))))
    (implies (and (fq468-auth-rom-request k envs outs)
                  (fq468-auth-dispatch-to-response-head-window n k envs outs)
                  (fq468-metadata-retirement-is-ready retire envs outs))
             (fq468-metadata-service-takes-result retire envs outs)))
  :hints (("Goal"
           :use (fq468-g50-tracked-response-head-uses-the-dispatch-bank-and-metadata-flag
                 fq468-g50-admitted-embedding-header-loads-the-pinned-model-word)
           :in-theory (e/d (fq468-metadata-retirement-is-ready fq468-metadata-service-takes-result
                            bitops::unsigned-byte-p-of-logapp bitops::logbitp-of-logapp-second)
                           (fq468-outputs fq468-after-clocks fq468-auth-rom-request fq468-clock
                            fq468-auth-rom-pin fq468-auth-response-pin fq468-metadata-route-pin
                            fq468-auth-dispatch-to-response-head-window fq468-auth-expand-metadata
                            logapp logbitp unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-admitted-embedding-header-reaches-its-own-tagged-service-response
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-after-clocks n (+ 2 k)))
         (first (+ 2 dispatch))
         (retire (fq468-after-clocks stalls first))
         (address (fq468-auth-request-write-pin 'address-seen k outs)))
    (implies (and (fq468-auth-admission-to-dispatch-window n k envs outs)
                  (unsigned-byte-p 18 address)
                  (fq468-auth-rom-request dispatch envs outs)
                  (fq468-metadata-latch-clock dispatch envs outs)
                  (fq468-auth-dispatch-to-response-head-window stalls dispatch envs outs)
                  (fq468-metadata-stall-window stalls first envs outs)
                  (fq468-metadata-retirement-is-ready retire envs outs))
             (and (equal (fq468-metadata-route-pin 'transfer retire outs) 1)
                  (equal (fq468-metadata-route-pin 'response-data retire outs)
                         (nth (- address 213744) *fq468-pinned-embedding-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-g50-admitted-embedding-metadata-request-returns-its-pinned-model-word
                 (:instance fq468-a-tracked-metadata-dispatch-provides-the-retirement-source
                   (k (fq468-after-clocks n (+ 2 k))) (n stalls)))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-admission-to-dispatch-window
                               fq468-auth-request-write-pin fq468-auth-rom-request fq468-metadata-latch-clock
                               fq468-auth-dispatch-to-response-head-window fq468-metadata-stall-window
                               fq468-metadata-retirement-is-ready fq468-metadata-service-takes-result
                               fq468-metadata-route-pin nth unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
