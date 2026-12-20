(in-package "SV")

(include-book "kv-ddr-response-fifo-packet-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-response-fifo-core-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-response-fifo-destination" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-response-low-sample (constraints k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval constraints (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(defund fq468-kv-ddr-response-app-packet-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-response-fifo-source-packet-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-response-core-packet-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-response-fifo-core-packet-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-response-app-packet-clock (k envs outs)
  (and (fq468-kv-ddr-response-low-sample
        (fq468-kv-ddr-response-fifo-source-packet-ports-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-kv-ddr-response-app-packet-pin 'valid-seen k outs))
       (unsigned-byte-p 2 (fq468-kv-ddr-response-app-packet-pin 'kind-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-response-app-packet-pin 'epoch-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-response-app-packet-pin 'fault-seen k outs))
       (unsigned-byte-p 256 (fq468-kv-ddr-response-app-packet-pin 'data-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-response-app-packet-pin 'ready-seen k outs))))

(defthm fq468-g50-kv-response-source-observes-the-app-valid-ready-and-typed-packet
  (let* ((outs (fq468-outputs envs initst))
         (valid (fq468-kv-ddr-response-app-packet-pin 'valid-seen k outs))
         (kind (fq468-kv-ddr-response-app-packet-pin 'kind-seen k outs))
         (epoch (fq468-kv-ddr-response-app-packet-pin 'epoch-seen k outs))
         (fault (fq468-kv-ddr-response-app-packet-pin 'fault-seen k outs))
         (data (fq468-kv-ddr-response-app-packet-pin 'data-seen k outs))
         (ready (fq468-kv-ddr-response-app-packet-pin 'ready-seen k outs)))
    (implies (fq468-kv-ddr-response-app-packet-clock k envs outs)
             (and (equal (fq468-kv-ddr-response-source-pin 'valid-seen k outs) valid)
                  (equal (fq468-kv-ddr-response-source-pin 'ready-seen k outs) ready)
                  (equal (fq468-kv-ddr-response-source-pin 'packet-seen k outs)
                         (fq468-kv-ddr-response-packet kind epoch fault data)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-app-packs-its-typed-reply-for-the-response-fifo (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-ddr-response-app-packet-clock fq468-kv-ddr-response-low-sample
                 fq468-kv-ddr-response-app-packet-pin fq468-kv-ddr-response-source-pin fq468-outputs
                 fq468-kv-ddr-response-fifo-source-packet-ports-fsm-output-map
                 fq468-kv-ddr-response-fifo-source-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take logapp unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-response-core-link-clock (k envs outs)
  (fq468-kv-ddr-response-low-sample
   (fq468-kv-ddr-response-fifo-core-ports-fsm-constraints) k envs outs))

(defthm fq468-g50-kv-response-core-observes-the-registered-fifo-offer
  (let* ((outs (fq468-outputs envs initst))
         (packet (fq468-kv-ddr-response-destination-pin 'data-seen k outs))
         (valid (fq468-kv-ddr-response-destination-pin 'valid-seen k outs)))
    (implies (and (fq468-kv-ddr-response-core-link-clock k envs outs)
                  (unsigned-byte-p 260 packet)
                  (unsigned-byte-p 1 valid))
             (and (equal (fq468-kv-ddr-response-core-packet-pin 'valid-seen k outs) valid)
                  (equal (fq468-kv-ddr-response-core-packet-pin 'packet-seen k outs) packet))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-response-fifo-offer-wires-drive-the-core-boundary (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-ddr-response-core-link-clock fq468-kv-ddr-response-low-sample
                 fq468-kv-ddr-response-core-packet-pin fq468-kv-ddr-response-destination-pin fq468-outputs
                 fq468-kv-ddr-response-fifo-core-packet-ports-fsm-output-map
                 fq468-kv-ddr-response-fifo-destination-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
