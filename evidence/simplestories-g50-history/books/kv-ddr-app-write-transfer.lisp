(in-package "SV")

(include-book "kv-ddr-app-write-offer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-request-fifo-offer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-ddr-app-write-wait-clock (k envs outs)
  (and (fq468-kv-ddr-app-write-retention-clock k envs outs)
       (fq468-kv-ddr-request-destination-clock k envs outs)
       (or (equal (fq468-kv-ddr-request-app-edge k envs) 0)
           (fq468-clock (fq468-kv-ddr-request-fifo-destination-ports-fsm-constraints) k envs outs))))

(defun fq468-kv-ddr-app-write-wait-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-ddr-app-write-wait-clock k envs outs)
         (fq468-kv-ddr-app-write-wait-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-kv-ddr-app-stalled-endpoint-holds-its-request-fifo-head
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-ddr-app-write-wait-clock k envs outs)
                  (fq468-kv-ddr-app-write-offer-state epoch address data k outs)
                  (unsigned-byte-p 1 epoch) (unsigned-byte-p 19 address) (unsigned-byte-p 256 data))
             (fq468-kv-ddr-request-offer-hold-clock k envs outs)))
  :hints (("Goal"
           :use fq468-g50-kv-app-keeps-the-registered-offer-and-shares-endpoint-ready
           :in-theory
           (e/d (fq468-kv-ddr-app-write-wait-clock fq468-kv-ddr-request-offer-hold-clock
                 fq468-kv-ddr-request-destination-advance fq468-kv-ddr-app-write-retention-clock
                 fq468-kv-ddr-app-waits-for-endpoint)
                (fq468-outputs fq468-kv-ddr-app-write-offer-state fq468-kv-ddr-app-write-retention-pin
                 fq468-kv-ddr-request-app-edge fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-destination-clock fq468-clock unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-app-and-request-fifo-keep-the-same-write-through-endpoint-waits
  (let* ((outs (fq468-outputs envs initst))
         (packet (fq468-kv-ddr-request-destination-pin 'data-seen k outs))
         (end (+ k (* 2 n))))
    (implies (and (natp k) (natp n)
                  (fq468-kv-ddr-app-write-wait-window n k envs outs)
                  (fq468-kv-ddr-app-write-offer-state epoch address data k outs)
                  (unsigned-byte-p 1 epoch) (unsigned-byte-p 19 address) (unsigned-byte-p 256 data)
                  (unsigned-byte-p 318 packet)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1))
             (and (fq468-kv-ddr-app-write-offer-state epoch address data end outs)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen end outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen end outs) packet))))
  :hints (("Goal"
           :induct (fq468-kv-ddr-app-write-wait-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-kv-ddr-app-write-wait-clock)
                           (fq468-outputs fq468-kv-ddr-app-write-offer-state
                            fq468-kv-ddr-app-write-retention-clock fq468-kv-ddr-request-destination-pin
                            fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-app-edge
                            fq468-kv-ddr-request-offer-hold-clock fq468-clock unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-kv-ddr-app-stalled-endpoint-holds-its-request-fifo-head
                 fq468-g50-kv-app-keeps-the-registered-offer-and-shares-endpoint-ready
                 fq468-g50-kv-request-fifo-keeps-a-live-offer-without-an-app-transfer)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-app-endpoint-ready-clock (k envs outs)
  (and (fq468-clock (fq468-kv-ddr-app-write-ports-fsm-constraints) k envs outs)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-low-seen k outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'fault-low-seen k outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'fault-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen k outs) 1)
       (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-rise-seen (+ 1 k) outs) 1)))

(local (defthm fq468-kv-ddr-app-ready-clock-accepts-the-registered-record
  (implies (and (fq468-kv-ddr-app-endpoint-ready-clock k envs outs)
                (fq468-kv-ddr-app-write-offer-state epoch address data k outs)
                (unsigned-byte-p 1 epoch) (unsigned-byte-p 19 address) (unsigned-byte-p 256 data))
           (fq468-kv-ddr-app-endpoint-write-clock k envs outs))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-app-endpoint-ready-clock fq468-kv-ddr-app-write-offer-state
                                     fq468-kv-ddr-app-endpoint-write-clock)))
  :rule-classes nil))

(local (defthm fq468-kv-ddr-endpoint-acceptance-is-physically-ready-at-the-request-fifo
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-ddr-app-endpoint-write-clock k envs outs)
             (equal (fq468-kv-ddr-request-destination-pin 'ready-seen k outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-app-returns-success-after-the-owned-endpoint-write-handshake
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-app-endpoint-write-clock fq468-kv-ddr-app-endpoint-write-pin
                 fq468-kv-ddr-request-destination-pin fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-app-write-ports-fsm-output-map
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-ddr-coordinates-fit-the-endpoint-address
  (implies (fq468-kv-ddr-app-addressed-write-fields epoch layer position head word data)
           (unsigned-byte-p 19 (fq468-kv-write-shadow-address layer position head word)))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-app-addressed-write-fields
                                     fq468-kv-write-shadow-address unsigned-byte-p)
                  :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-ddr-addressed-write-fits-the-packet-and-endpoint
  (implies (fq468-kv-ddr-app-addressed-write-fields epoch layer position head word data)
           (and (unsigned-byte-p 1 epoch) (unsigned-byte-p 256 data)
                (unsigned-byte-p 19 (fq468-kv-write-shadow-address layer position head word))
                (unsigned-byte-p 318 (fq468-kv-ddr-addressed-write-packet epoch layer position head word data))))
  :hints (("Goal"
           :use fq468-kv-ddr-coordinates-fit-the-endpoint-address
           :in-theory (e/d (fq468-kv-ddr-app-addressed-write-fields
                            fq468-kv-ddr-addressed-write-packet fq468-kv-ddr-write-packet
                            bitops::unsigned-byte-p-of-logapp)
                           (logapp fq468-kv-write-shadow-address unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-app-accepts-the-address-and-data-from-the-dequeued-fifo-head
  (let* ((outs (fq468-outputs envs initst))
         (saved (+ 2 k))
         (accept (+ saved (* 2 stalls)))
         (packet (fq468-kv-ddr-addressed-write-packet epoch layer position head word data))
         (address (fq468-kv-write-shadow-address layer position head word)))
    (implies (and (natp k) (natp stalls)
                  (fq468-kv-ddr-app-addressed-write-fields epoch layer position head word data)
                  (fq468-kv-ddr-app-fifo-capture-clock k envs outs)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen k outs) packet)
                  (fq468-kv-ddr-app-write-wait-window stalls saved envs outs)
                  (fq468-kv-ddr-app-endpoint-ready-clock accept envs outs)
                  (fq468-kv-ddr-request-destination-clock accept envs outs)
                  (equal (fq468-kv-ddr-request-app-edge accept envs) 1))
             (and (fq468-kv-ddr-app-endpoint-write-clock accept envs outs)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen accept outs) epoch)
                  (equal (fq468-kv-ddr-request-destination-pin 'pop accept outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen accept outs) packet)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-take accept outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-write accept outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address accept outs) address)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data accept outs) data))))
  :hints (("Goal"
           :use (fq468-g50-kv-app-fifo-head-establishes-the-registered-endpoint-offer
                 fq468-kv-ddr-addressed-write-fits-the-packet-and-endpoint
                 (:instance fq468-g50-kv-app-and-request-fifo-keep-the-same-write-through-endpoint-waits
                   (k (+ 2 k)) (n stalls)
                   (address (fq468-kv-write-shadow-address layer position head word)))
                 (:instance fq468-kv-ddr-app-ready-clock-accepts-the-registered-record
                   (k (+ 2 k (* 2 stalls))) (outs (fq468-outputs envs initst))
                   (address (fq468-kv-write-shadow-address layer position head word)))
                 (:instance fq468-kv-ddr-endpoint-acceptance-is-physically-ready-at-the-request-fifo
                   (k (+ 2 k (* 2 stalls))))
                 (:instance fq468-g50-kv-request-destination-clock-updates-the-physical-control
                   (k (+ 2 k (* 2 stalls))))
                 (:instance fq468-g50-kv-app-endpoint-write-acceptance-publishes-the-matching-success
                   (k (+ 2 k (* 2 stalls)))))
           :in-theory
           (e/d (fq468-kv-ddr-app-write-offer-state)
                (fq468-outputs fq468-kv-ddr-app-endpoint-write-pin fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-app-addressed-write-fields fq468-kv-ddr-app-fifo-capture-clock
                 fq468-kv-ddr-addressed-write-packet fq468-kv-write-shadow-address fq468-kv-ddr-app-write-wait-window
                 fq468-kv-ddr-app-endpoint-ready-clock fq468-kv-ddr-app-endpoint-write-clock
                 fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-app-edge loghead unsigned-byte-p
                 fq468-kv-ddr-response-app-packet-pin))
           :do-not-induct t))
  :rule-classes nil)
