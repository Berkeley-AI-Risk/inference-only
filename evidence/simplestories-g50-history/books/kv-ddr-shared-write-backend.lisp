(in-package "SV")

(include-book "kv-ddr-shared-write-command-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-write-command-hold-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-raw-write-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-shared-write-return-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-app-write-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-shared-backend-pin (stage name k outs)
  (fq468-projection-tile-pin
   name
   (case stage
     (capture (fq468-kv-ddr-shared-write-command-ports-fsm-output-map))
     (hold (fq468-kv-ddr-shared-write-command-hold-ports-fsm-output-map))
     (raw (fq468-kv-ddr-shared-raw-write-ports-fsm-output-map))
     (return (fq468-kv-ddr-shared-write-return-ports-fsm-output-map)))
   k outs))

(defund fq468-kv-ddr-shared-raw-ready (k envs)
  (lhs-eval-zx '("private_endpoint_req_ready_i") (nth k envs)))

(defund fq468-kv-ddr-shared-backend-write (address data k outs)
  (and (equal (fq468-kv-ddr-shared-backend-pin 'hold 'valid-seen k outs) 1)
       (equal (fq468-kv-ddr-shared-backend-pin 'hold 'owner-seen k outs) 1)
       (equal (fq468-kv-ddr-shared-backend-pin 'hold 'write-seen k outs) 1)
       (equal (fq468-kv-ddr-shared-backend-pin 'hold 'address-seen k outs) address)
       (equal (fq468-kv-ddr-shared-backend-pin 'hold 'data-seen k outs) data)))

(defund fq468-kv-ddr-shared-command-take-clock (k envs outs)
  (let* ((middle (+ 1 k))
         (addr (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k outs))
         (data (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k outs))
         (command (fq468-kv-ddr-shared-backend-pin 'capture 'command-seen k outs))
         (ready (fq468-kv-ddr-shared-raw-ready k envs)))
    (and (fq468-clock (fq468-kv-ddr-shared-write-command-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'enabled-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'enabled-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'room-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'room-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'select-kv-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'select-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'fire-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'fire-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'write-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'write-rise-seen middle outs) 1)
         (unsigned-byte-p 1 command)
         (unsigned-byte-p 1 ready)
         (fq468-kv-ddr-command-slot-can-save-data command ready)
         (unsigned-byte-p 19 addr)
         (unsigned-byte-p 256 data)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'address-rise-seen middle outs) addr)
         (equal (fq468-kv-ddr-shared-backend-pin 'capture 'data-rise-seen middle outs) data))))

(defthm fq468-g50-kv-shared-command-clock-saves-the-backend-input-write
  (let* ((outs (fq468-outputs envs initst))
         (address (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k outs))
         (data (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k outs)))
    (implies (fq468-kv-ddr-shared-command-take-clock k envs outs)
             (fq468-kv-ddr-shared-backend-write address data (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-backend-saves-the-taken-queue-write-in-the-raw-command
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-command-take-clock fq468-kv-ddr-shared-backend-write
                 fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-shared-raw-ready
                 fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-command-ports-fsm-output-map
                 fq468-kv-ddr-shared-write-command-hold-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-shared-command-hold-clock (k envs outs)
  (let ((middle (+ 1 k))
        (edge (fq468-kv-ddr-request-app-edge k envs))
        (ready (fq468-kv-ddr-shared-raw-ready k envs)))
    (and (fq468-clock (fq468-kv-ddr-shared-write-command-hold-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-shared-backend-pin 'hold 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'hold 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'hold 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'hold 'enabled-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'hold 'enabled-rise-seen middle outs) 1)
         (unsigned-byte-p 1 edge)
         (unsigned-byte-p 1 ready)
         (fq468-kv-ddr-shared-command-waits edge ready))))

(defthm fq468-g50-kv-shared-command-clock-keeps-the-registered-write
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-ddr-shared-command-hold-clock k envs outs)
                  (fq468-kv-ddr-shared-backend-write address data k outs)
                  (unsigned-byte-p 19 address)
                  (unsigned-byte-p 256 data))
             (fq468-kv-ddr-shared-backend-write address data (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-backend-holds-the-write-until-a-raw-transfer
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-command-hold-clock fq468-kv-ddr-shared-backend-write
                 fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-shared-raw-ready fq468-kv-ddr-request-app-edge
                 fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-command-hold-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-ddr-shared-command-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-ddr-shared-command-hold-clock k envs outs)
         (fq468-kv-ddr-shared-command-hold-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-kv-shared-command-retains-the-same-write-through-raw-stalls
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-ddr-shared-command-hold-window n k envs outs)
                  (fq468-kv-ddr-shared-backend-write address data k outs)
                  (unsigned-byte-p 19 address)
                  (unsigned-byte-p 256 data))
             (fq468-kv-ddr-shared-backend-write address data (+ k (* 2 n)) outs)))
  :hints (("Goal"
           :induct (fq468-kv-ddr-shared-command-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-ddr-shared-backend-write
                               fq468-kv-ddr-shared-command-hold-clock unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-shared-command-clock-keeps-the-registered-write
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-shared-raw-write-clock (k envs outs)
  (let ((middle (+ 1 k)))
    (and (fq468-clock (fq468-kv-ddr-shared-raw-write-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'enabled-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'enabled-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'command-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'writing-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'previous-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'fire-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'returning-seen middle outs) 0))))

(defthm fq468-g50-kv-shared-raw-clock-accepts-the-held-record-and-produces-a-backend-reply
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k)))
    (implies (and (fq468-kv-ddr-shared-raw-write-clock k envs outs)
                  (fq468-kv-ddr-shared-backend-write address data k outs)
                  (unsigned-byte-p 19 address)
                  (unsigned-byte-p 256 data))
             (and (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-valid k outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write k outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-fire k outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address k outs) address)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data k outs) data)
                  (equal (fq468-kv-ddr-shared-backend-pin 'return 'back-valid-seen after outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-raw-write-contact-presents-the-saved-command-and-starts-its-completion
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-raw-write-clock fq468-kv-ddr-shared-backend-write
                 fq468-kv-ddr-shared-backend-pin fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-shared-raw-write-ports-fsm-output-map
                 fq468-kv-ddr-shared-write-command-hold-ports-fsm-output-map
                 fq468-kv-ddr-shared-write-return-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-shared-write-return-clock (k envs outs)
  (let ((middle (+ 1 k))
        (after (+ 2 k)))
    (and (fq468-clock (fq468-kv-ddr-shared-write-return-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'reset-after-seen after outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'front-fault-low-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'front-fault-rise-seen middle outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'front-fault-after-seen after outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'back-fault-low-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'back-fault-rise-seen middle outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'pending-seen k outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'front-valid-seen k outs) 0)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'back-valid-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'backend-offers-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'frontend-ready-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-shared-backend-pin 'return 'writing-seen after outs) 1))))

(defthm fq468-g50-kv-shared-return-clock-makes-the-app-write-ready
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-ddr-shared-write-return-clock k envs outs)
                  (equal (fq468-kv-ddr-shared-backend-pin 'return 'back-valid-seen k outs) 1))
             (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen (+ 2 k) outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-shared-write-return-enables-the-typed-acknowledgment
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-shared-write-return-clock fq468-kv-ddr-shared-backend-pin
                 fq468-kv-ddr-app-endpoint-write-pin fq468-outputs fq468-clock fq468-projection-tile-pin
                 fq468-kv-ddr-shared-write-return-ports-fsm-output-map fq468-kv-ddr-app-write-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-kv-ddr-shared-command-take-clock-defines-its-address-and-data
  (implies (fq468-kv-ddr-shared-command-take-clock k envs outs)
           (and (unsigned-byte-p 19 (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k outs))
                (unsigned-byte-p 256 (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k outs))))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-shared-command-take-clock)))
  :rule-classes nil))

(defthm fq468-g50-kv-shared-backend-takes-the-queue-write-to-raw-ddr-and-returns-ready
  (let* ((outs (fq468-outputs envs initst))
         (address (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k outs))
         (data (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k outs))
         (ready-clock (+ 2 k (* 2 stalls)))
         (return-clock (+ 2 ready-clock)))
    (implies (and (natp k) (natp stalls)
                  (fq468-kv-ddr-shared-command-take-clock k envs outs)
                  (fq468-kv-ddr-shared-command-hold-window stalls (+ 2 k) envs outs)
                  (fq468-kv-ddr-shared-raw-write-clock ready-clock envs outs)
                  (fq468-kv-ddr-shared-write-return-clock return-clock envs outs))
             (and (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-valid ready-clock outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write ready-clock outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-fire ready-clock outs) 1)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address ready-clock outs) address)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data ready-clock outs) data)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'ready-seen (+ 2 return-clock) outs) 1))))
  :hints (("Goal"
           :use (fq468-g50-kv-shared-command-clock-saves-the-backend-input-write
                 (:instance fq468-kv-ddr-shared-command-take-clock-defines-its-address-and-data
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-kv-shared-command-retains-the-same-write-through-raw-stalls
                   (n stalls) (k (+ 2 k))
                   (address (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k (fq468-outputs envs initst)))
                   (data (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k (fq468-outputs envs initst))))
                 (:instance fq468-g50-kv-shared-raw-clock-accepts-the-held-record-and-produces-a-backend-reply
                   (k (+ 2 k (* 2 stalls)))
                   (address (fq468-kv-ddr-shared-backend-pin 'capture 'address-seen k (fq468-outputs envs initst)))
                   (data (fq468-kv-ddr-shared-backend-pin 'capture 'data-seen k (fq468-outputs envs initst))))
                 (:instance fq468-g50-kv-shared-return-clock-makes-the-app-write-ready
                   (k (+ 4 k (* 2 stalls)))))
           :in-theory
           (disable fq468-outputs fq468-kv-ddr-shared-backend-pin fq468-kv-ddr-shared-backend-write
                    fq468-kv-ddr-shared-command-take-clock fq468-kv-ddr-shared-command-hold-window
                    fq468-kv-ddr-shared-raw-write-clock fq468-kv-ddr-shared-write-return-clock
                    fq468-kv-ddr-app-endpoint-write-pin unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
