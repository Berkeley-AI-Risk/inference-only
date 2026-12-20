(in-package "SV")

(include-book "kv-ddr-app-fifo-write-capture-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-app-write-retention-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-response-fifo-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-request-fifo-destination" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-app-write-offer-state (epoch address data k outs)
  (and (equal (fq468-kv-ddr-app-endpoint-write-pin 'phase-seen k outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'offered-seen k outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'rejected-seen k outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'poisoned-seen k outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'kind-seen k outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'writing-seen k outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen k outs) epoch)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'address-seen k outs) address)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'data-seen k outs) data)))

(defund fq468-kv-ddr-app-fifo-capture-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-app-fifo-capture-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-app-fifo-capture-clock (k envs outs)
  (and (fq468-clock (fq468-kv-ddr-app-fifo-capture-ports-fsm-constraints) k envs outs)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'reset-low-seen k outs) 1)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'fault-low-seen k outs) 0)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'fault-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'phase-seen k outs) 0)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'offered-seen k outs) 0)
       (equal (fq468-kv-ddr-app-fifo-capture-pin 'returning-seen k outs) 0)))

(defund fq468-kv-ddr-app-addressed-write-fields (epoch layer position head word data)
  (and (unsigned-byte-p 1 epoch) (unsigned-byte-p 3 layer) (< layer 6)
       (unsigned-byte-p 12 position) (< position 2048)
       (unsigned-byte-p 1 head) (unsigned-byte-p 4 word) (< word 9)
       (unsigned-byte-p 256 data)
       (implies (equal word 8) (unsigned-byte-p 16 data))))

(defthm fq468-g50-kv-app-fifo-head-establishes-the-registered-endpoint-offer
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (packet (fq468-kv-ddr-addressed-write-packet epoch layer position head word data))
         (address (fq468-kv-write-shadow-address layer position head word)))
    (implies (and (fq468-kv-ddr-app-fifo-capture-clock k envs outs)
                  (fq468-kv-ddr-app-addressed-write-fields epoch layer position head word data)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen k outs) packet))
             (and (equal (fq468-kv-ddr-app-fifo-capture-pin 'legal k outs) 1)
                  (equal (fq468-kv-ddr-app-fifo-capture-pin 'checked-address k outs) address)
                  (equal (fq468-kv-ddr-request-destination-pin 'pop k outs) 0)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen next outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen next outs) packet)
                  (fq468-kv-ddr-app-write-offer-state epoch address data next outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-app-captures-the-addressed-fifo-head-without-dequeuing-it
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-app-fifo-capture-clock fq468-kv-ddr-app-fifo-capture-pin
                 fq468-kv-ddr-app-addressed-write-fields fq468-kv-ddr-app-write-offer-state
                 fq468-kv-ddr-app-endpoint-write-pin fq468-kv-ddr-request-destination-pin
                 fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-app-fifo-capture-ports-fsm-output-map fq468-kv-ddr-app-write-ports-fsm-output-map
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p logapp loghead fq468-kv-ddr-addressed-write-packet fq468-kv-write-shadow-address
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-app-write-retention-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-app-write-retention-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-app-write-retention-clock (k envs outs)
  (let ((ready (fq468-kv-ddr-app-write-retention-pin 'ready-seen k outs))
        (edge (fq468-kv-ddr-request-app-edge k envs)))
    (and (fq468-clock (fq468-kv-ddr-app-write-retention-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-app-write-retention-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-app-write-retention-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-kv-ddr-app-write-retention-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-app-write-retention-pin 'fault-low-seen k outs) 0)
         (equal (fq468-kv-ddr-app-write-retention-pin 'fault-rise-seen (+ 1 k) outs) 0)
         (unsigned-byte-p 1 ready)
         (unsigned-byte-p 1 edge)
         (equal (fq468-kv-ddr-app-write-retention-pin 'ready-rise-seen (+ 1 k) outs) ready)
         (fq468-kv-ddr-app-waits-for-endpoint edge ready))))

(defthm fq468-g50-kv-app-keeps-the-registered-offer-and-shares-endpoint-ready
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (ready (fq468-kv-ddr-app-write-retention-pin 'ready-seen k outs)))
    (implies (and (fq468-kv-ddr-app-write-retention-clock k envs outs)
                  (fq468-kv-ddr-app-write-offer-state epoch address data k outs)
                  (unsigned-byte-p 1 epoch) (unsigned-byte-p 19 address) (unsigned-byte-p 256 data))
             (and (equal (fq468-kv-ddr-request-destination-pin 'ready-seen k outs) ready)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-valid k outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address k outs) address)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data k outs) data)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-write k outs) 1)
                  (fq468-kv-ddr-app-write-offer-state epoch address data next outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-app-keeps-a-qualified-write-offer-through-an-endpoint-stall
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-app-write-retention-clock fq468-kv-ddr-app-write-retention-pin
                 fq468-kv-ddr-app-write-offer-state fq468-kv-ddr-app-endpoint-write-pin
                 fq468-kv-ddr-request-destination-pin fq468-kv-ddr-request-app-edge
                 fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-app-write-retention-ports-fsm-output-map fq468-kv-ddr-app-write-ports-fsm-output-map
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
