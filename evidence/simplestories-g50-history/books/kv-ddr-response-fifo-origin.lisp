(in-package "SV")

(include-book "kv-ddr-response-fifo-endpoints" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-app-write-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-app-endpoint-write-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-app-write-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-app-endpoint-write-clock (k envs outs)
  (let ((middle (+ 1 k))
        (next (+ 2 k)))
    (and (fq468-clock (fq468-kv-ddr-app-write-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-after-seen next outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'fault-low-seen k outs) 0)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'fault-rise-seen middle outs) 0)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'phase-seen k outs) 0)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'offered-seen k outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'rejected-seen k outs) 0)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'poisoned-seen k outs) 0)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'kind-seen k outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'writing-seen k outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen k outs) 1)
         (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-rise-seen middle outs) 1)
         (unsigned-byte-p 1 (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen k outs))
         (unsigned-byte-p 19 (fq468-kv-ddr-app-endpoint-write-pin 'address-seen k outs))
         (unsigned-byte-p 256 (fq468-kv-ddr-app-endpoint-write-pin 'data-seen k outs)))))

(defthm fq468-g50-kv-app-endpoint-write-acceptance-publishes-the-matching-success
  (let* ((outs (fq468-outputs envs initst))
         (reply (+ 2 k))
         (epoch (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen k outs)))
    (implies (fq468-kv-ddr-app-endpoint-write-clock k envs outs)
             (and (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-take k outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-write k outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address k outs)
                         (fq468-kv-ddr-app-endpoint-write-pin 'address-seen k outs))
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data k outs)
                         (fq468-kv-ddr-app-endpoint-write-pin 'data-seen k outs))
                  (equal (fq468-kv-ddr-response-app-packet-pin 'valid-seen reply outs) 1)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'kind-seen reply outs) 1)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'epoch-seen reply outs) epoch)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'fault-seen reply outs) 0)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'data-seen reply outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-app-returns-success-after-the-owned-endpoint-write-handshake
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-app-endpoint-write-clock fq468-kv-ddr-app-endpoint-write-pin
                 fq468-kv-ddr-response-app-packet-pin fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-app-write-ports-fsm-output-map
                 fq468-kv-ddr-response-fifo-source-packet-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
