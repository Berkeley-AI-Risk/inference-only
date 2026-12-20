(in-package "SV")

(include-book "kv-ddr-shared-write-queue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-write-backend" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-app-shared-write-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-shared-app-admission-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-app-shared-write-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-shared-app-admission-clock (k envs outs)
  (let ((middle (+ 1 k)))
    (and (fq468-clock (fq468-kv-ddr-app-shared-write-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-request-app-edge k envs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'pending-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'offer-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'offer-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'writing-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'writing-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'ready-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'ready-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'reply-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-app-admission-pin 'reply-rise-seen middle outs) 0)
         (unsigned-byte-p 1 (fq468-kv-ddr-shared-app-admission-pin 'reply-ready-seen k outs)))))

(defthm fq468-g50-kv-shared-app-admission-clock-starts-the-write-without-acknowledging-it
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-ddr-shared-app-admission-clock k envs outs)
             (and (equal (fq468-kv-ddr-shared-queue-pin 'contact 'admitted k outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen k outs) 0)
                  (equal (fq468-kv-ddr-shared-app-admission-pin 'pending-seen (+ 2 k) outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-app-write-is-admitted-once-and-acknowledged-on-return
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-app-admission-clock fq468-kv-ddr-shared-app-admission-pin
                 fq468-kv-ddr-shared-queue-pin fq468-kv-ddr-app-endpoint-write-pin
                 fq468-kv-ddr-request-app-edge fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-app-shared-write-ports-fsm-output-map fq468-kv-ddr-shared-write-contact-ports-fsm-output-map
                 fq468-kv-ddr-app-write-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-kv-ddr-shared-backend-input-is-the-physical-queue-head
  (and (equal (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k outs)
              (fq468-kv-ddr-shared-queue-pin 'hold 'address k outs))
       (equal (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k outs)
              (fq468-kv-ddr-shared-queue-pin 'hold 'data k outs))
       (equal (fq468-kv-ddr-shared-queue-pin 'contact 'backend-take k outs)
              (fq468-kv-ddr-shared-backend-pin 'capture 'fire-seen k outs)))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-shared-queue-pin fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-command-ports-fsm-output-map fq468-kv-ddr-shared-write-contact-ports-fsm-output-map
                 fq468-kv-ddr-shared-write-admission-hold-ports-fsm-output-map)
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))))

(local (defthm fq468-kv-ddr-shared-command-take-clock-observes-a-backend-take
  (implies (fq468-kv-ddr-shared-command-take-clock k envs outs)
           (equal (fq468-kv-ddr-shared-queue-pin 'contact 'backend-take k outs) 1))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-shared-command-take-clock)))
  :rule-classes nil))

(defthm fq468-g50-kv-admitted-app-write-crosses-shared-ddr-and-enables-the-app-acknowledgment
  (let* ((outs (fq468-outputs envs initst))
         (address (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address k outs))
         (data (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data k outs))
         (take (+ 2 k (* 2 arbitration-waits)))
         (raw (+ 2 take (* 2 raw-waits)))
         (reply (+ 2 raw))
         (ack (+ 2 reply)))
    (implies (and (natp k) (natp arbitration-waits) (natp raw-waits)
                  (fq468-kv-ddr-shared-app-admission-clock k envs outs)
                  (fq468-kv-ddr-shared-queue-admit-clock k envs outs)
                  (fq468-kv-ddr-shared-queue-hold-window arbitration-waits (+ 2 k) envs outs)
                  (fq468-kv-ddr-shared-queue-contact-clock take envs outs)
                  (fq468-kv-ddr-shared-command-take-clock take envs outs)
                  (fq468-kv-ddr-shared-command-hold-window raw-waits (+ 2 take) envs outs)
                  (fq468-kv-ddr-shared-raw-write-clock raw envs outs)
                  (fq468-kv-ddr-shared-write-return-clock reply envs outs))
             (and (equal (fq468-kv-ddr-shared-queue-pin 'contact 'admitted k outs) 1)
                  (equal (fq468-kv-ddr-shared-queue-pin 'admit 'push k outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen k outs) 0)
                  (equal (fq468-kv-ddr-shared-queue-pin 'admit 'pop take outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-valid raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-fire raw outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address raw outs) address)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data raw outs) data)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen ack outs) 1))))
  :hints (("Goal"
           :use (fq468-g50-kv-shared-app-admission-clock-starts-the-write-without-acknowledging-it
                 fq468-g50-kv-shared-queue-admits-the-actual-app-endpoint-write
                 (:instance fq468-g50-kv-shared-queue-keeps-the-admitted-write-through-arbitration-waits
                   (n arbitration-waits) (k (+ 2 k))
                   (address (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address k (fq468-outputs envs initst)))
                   (data (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data k (fq468-outputs envs initst))))
                 (:instance fq468-g50-kv-shared-queue-clock-pushes-on-admission-and-pops-on-backend-take
                   (k (+ 2 k (* 2 arbitration-waits))))
                 (:instance fq468-kv-ddr-shared-command-take-clock-observes-a-backend-take
                   (k (+ 2 k (* 2 arbitration-waits))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-kv-shared-backend-takes-the-queue-write-to-raw-ddr-and-returns-ready
                   (k (+ 2 k (* 2 arbitration-waits))) (stalls raw-waits)))
           :in-theory
           (e/d (fq468-kv-ddr-shared-queue-head)
                (fq468-outputs fq468-kv-ddr-shared-app-admission-pin fq468-kv-ddr-shared-queue-pin
                 fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-app-endpoint-write-pin
                 fq468-kv-ddr-shared-app-admission-clock fq468-kv-ddr-shared-queue-admit-clock
                 fq468-kv-ddr-shared-queue-hold-window fq468-kv-ddr-shared-queue-contact-clock
                 fq468-kv-ddr-shared-command-take-clock fq468-kv-ddr-shared-command-hold-window
                 fq468-kv-ddr-shared-raw-write-clock fq468-kv-ddr-shared-write-return-clock))
           :do-not-induct t))
  :rule-classes nil)
