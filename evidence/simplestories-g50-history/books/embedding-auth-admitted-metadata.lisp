(in-package "SV")

(include-book "embedding-auth-metadata-delivery"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-request-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-auth-admission-to-dispatch-window (n k envs outs)
  (let* ((first (+ 2 k))
         (dispatch (fq468-after-clocks n first))
         (rank (- (fq468-auth-queue-control-pin 'req-count-seen k outs)
                  (fq468-auth-queue-control-pin 'dispatch-seen k outs))))
    (and (fq468-auth-request-history-clock k envs outs)
         (fq468-auth-request-head-agrees k outs)
         (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
         (fq468-auth-request-survives n first rank envs outs)
         (equal (fq468-auth-request-rank-after n first rank outs) 0)
         (fq468-auth-request-history-clock dispatch envs outs)
         (equal (fq468-auth-queue-control-pin 'dispatch-seen dispatch outs) 1))))

(defthm fq468-g50-tracked-admission-address-reaches-the-dispatch-register
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-after-clocks n (+ 2 k)))
         (address (fq468-auth-request-write-pin 'address-seen k outs)))
    (implies (and (fq468-auth-admission-to-dispatch-window n k envs outs)
                  (unsigned-byte-p 18 address))
             (equal (fq468-auth-request-head-pin 'head-seen dispatch outs) address)))
  :hints (("Goal"
           :use fq468-g50-admitted-service-request-dispatches-its-original-address
           :in-theory (e/d (fq468-auth-admission-to-dispatch-window acl2::loghead-identity)
                           (fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin
                            fq468-auth-request-survives fq468-auth-request-rank-after
                            fq468-auth-request-history-clock fq468-auth-request-head-agrees
                            fq468-auth-request-head-pin fq468-auth-request-write-pin loghead unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-auth-rom-and-request-head-probes-match
  (equal (fq468-auth-rom-pin 'head-seen dispatch outs)
         (fq468-auth-request-head-pin 'head-seen dispatch outs))
  :hints (("Goal" :in-theory (enable fq468-auth-rom-pin fq468-auth-request-head-pin
                                    fq468-auth-metadata-rom-fsm-output-map fq468-auth-request-head-fsm-output-map)))))

(local (defthm fq468-auth-tracked-dispatch-sample-is-natural
  (implies (fq468-auth-admission-to-dispatch-window n k envs outs)
           (natp (fq468-after-clocks n (+ 2 k))))
  :hints (("Goal" :in-theory (e/d (fq468-auth-admission-to-dispatch-window fq468-auth-request-history-clock fq468-clock)
                                 (fq468-after-clocks fq468-auth-healthy-queue-clock fq468-auth-request-slot-clock
                                  fq468-auth-queue-control-pin fq468-auth-request-head-pin))))))

(defthm fq468-g50-admitted-embedding-metadata-request-returns-its-pinned-model-word
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-after-clocks n (+ 2 k)))
         (first (+ 2 dispatch))
         (retire (fq468-after-clocks stalls first))
         (address (fq468-auth-request-write-pin 'address-seen k outs)))
    (implies (and (fq468-auth-admission-to-dispatch-window n k envs outs)
                  (unsigned-byte-p 18 address)
                  (fq468-auth-rom-request dispatch envs outs)
                  (fq468-metadata-latch-clock dispatch envs outs)
                  (fq468-metadata-stall-window stalls first envs outs)
                  (fq468-metadata-service-takes-result retire envs outs))
             (and (equal (fq468-metadata-route-pin 'transfer retire outs) 1)
                  (equal (fq468-metadata-route-pin 'response-data retire outs)
                         (nth (- address 213744) *fq468-pinned-embedding-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-g50-tracked-admission-address-reaches-the-dispatch-register
                 (:instance fq468-g50-the-loaded-embedding-header-survives-stalls-to-its-service-transfer
                   (k (fq468-after-clocks n (+ 2 k))) (n stalls)))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-admission-to-dispatch-window
                               fq468-auth-rom-request fq468-auth-rom-pin fq468-auth-request-head-pin
                               fq468-auth-request-write-pin fq468-metadata-latch-clock fq468-metadata-stall-window
                               fq468-metadata-service-takes-result fq468-metadata-route-pin unsigned-byte-p nth)
           :do-not-induct t))
  :rule-classes nil)
