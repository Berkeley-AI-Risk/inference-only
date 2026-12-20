(in-package "SV")

(include-book "kv-ddr-shared-write-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-shared-app-acknowledgment-clock (k envs outs)
  (and (fq468-clock (fq468-kv-ddr-app-write-ports-fsm-constraints) k envs outs)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-low-seen k outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'fault-low-seen k outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'fault-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-rise-seen (+ 1 k) outs) 1)))

(local (defthm fq468-kv-ddr-shared-app-acknowledgment-qualifies-the-still-owned-write
  (implies (and (fq468-kv-ddr-shared-app-acknowledgment-clock k envs outs)
                (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen k outs) 1)
                (fq468-kv-ddr-app-write-offer-state epoch address data k outs)
                (unsigned-byte-p 1 epoch)
                (unsigned-byte-p 19 address)
                (unsigned-byte-p 256 data))
           (fq468-kv-ddr-app-endpoint-write-clock k envs outs))
  :hints (("Goal"
           :in-theory (enable fq468-kv-ddr-shared-app-acknowledgment-clock
                              fq468-kv-ddr-app-write-offer-state fq468-kv-ddr-app-endpoint-write-clock)))
  :rule-classes nil))

(local (defthm fq468-kv-ddr-first-app-wait-clock-qualifies-retention
  (implies (and (natp n) (< 0 n)
                (fq468-kv-ddr-app-write-wait-window n k envs outs))
           (fq468-kv-ddr-app-write-retention-clock k envs outs))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-app-write-wait-window fq468-kv-ddr-app-write-wait-clock)))
  :rule-classes nil))

(defthm fq468-g50-kv-app-write-acknowledges-the-same-record-taken-at-raw-ddr
  (let* ((outs (fq468-outputs envs initst))
         (take (+ 2 k (* 2 arbitration-waits)))
         (raw (+ 2 take (* 2 raw-waits)))
         (reply (+ 2 raw))
         (ack (+ 2 reply))
         (after (+ 2 ack))
         (waits (+ 4 arbitration-waits raw-waits)))
    (implies (and (natp k) (natp arbitration-waits) (natp raw-waits)
                  (fq468-kv-ddr-shared-app-admission-clock k envs outs)
                  (fq468-kv-ddr-shared-queue-admit-clock k envs outs)
                  (fq468-kv-ddr-shared-queue-hold-window arbitration-waits (+ 2 k) envs outs)
                  (fq468-kv-ddr-shared-queue-contact-clock take envs outs)
                  (fq468-kv-ddr-shared-command-take-clock take envs outs)
                  (fq468-kv-ddr-shared-command-hold-window raw-waits (+ 2 take) envs outs)
                  (fq468-kv-ddr-shared-raw-write-clock raw envs outs)
                  (fq468-kv-ddr-shared-write-return-clock reply envs outs)
                  (fq468-kv-ddr-app-write-offer-state epoch address data k outs)
                  (unsigned-byte-p 1 epoch) (unsigned-byte-p 19 address) (unsigned-byte-p 256 data)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 318 (fq468-kv-ddr-request-destination-pin 'data-seen k outs))
                  (fq468-kv-ddr-app-write-wait-window waits k envs outs)
                  (fq468-kv-ddr-shared-app-acknowledgment-clock ack envs outs))
             (and (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-fire raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address raw outs) address)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data raw outs) data)
                  (fq468-kv-ddr-app-endpoint-write-clock ack envs outs)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-take ack outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-write ack outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address ack outs) address)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data ack outs) data)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'valid-seen after outs) 1)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'kind-seen after outs) 1)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'epoch-seen after outs) epoch)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'fault-seen after outs) 0)
                  (equal (fq468-kv-ddr-response-app-packet-pin 'data-seen after outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-kv-admitted-app-write-crosses-shared-ddr-and-enables-the-app-acknowledgment
                 (:instance fq468-kv-ddr-first-app-wait-clock-qualifies-retention
                   (n (+ 4 arbitration-waits raw-waits)) (outs (fq468-outputs envs initst)))
                 fq468-g50-kv-app-keeps-the-registered-offer-and-shares-endpoint-ready
                 (:instance fq468-g50-kv-app-and-request-fifo-keep-the-same-write-through-endpoint-waits
                   (n (+ 4 arbitration-waits raw-waits)))
                 (:instance fq468-kv-ddr-shared-app-acknowledgment-qualifies-the-still-owned-write
                   (k (+ 8 k (* 2 arbitration-waits) (* 2 raw-waits))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-kv-app-endpoint-write-acceptance-publishes-the-matching-success
                   (k (+ 8 k (* 2 arbitration-waits) (* 2 raw-waits)))))
           :in-theory
           (e/d (fq468-kv-ddr-app-write-offer-state)
                (fq468-outputs fq468-kv-ddr-shared-app-admission-clock fq468-kv-ddr-shared-queue-admit-clock
                 fq468-kv-ddr-shared-queue-hold-window fq468-kv-ddr-shared-queue-contact-clock
                 fq468-kv-ddr-shared-command-take-clock fq468-kv-ddr-shared-command-hold-window
                 fq468-kv-ddr-shared-raw-write-clock fq468-kv-ddr-shared-write-return-clock
                 fq468-kv-ddr-shared-app-acknowledgment-clock fq468-kv-ddr-app-write-retention-clock
                 fq468-kv-ddr-app-write-wait-window fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-app-endpoint-write-pin fq468-kv-ddr-app-endpoint-write-clock
                 fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-response-app-packet-pin unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
