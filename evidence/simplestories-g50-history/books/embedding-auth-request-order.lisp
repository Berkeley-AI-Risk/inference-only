(in-package "SV")

(include-book "embedding-auth-request-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-response-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-auth-request-address-at-rank (rank k outs)
  (fq468-auth-request-cell
   (fq468-service-queue-advance 6 (fq468-auth-queue-control-pin 'req-read-seen k outs) rank)
   (fq468-auth-request-write-pin 'fifo-seen k outs)))

(defund fq468-auth-request-head-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-request-head-fsm-output-map))) (nth k outs)))

(local (defthm fq468-auth-request-order-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-auth-request-first-sample-has-no-override
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-auth-request-control-probes-agree
  (and (equal (fq468-auth-queue-control-pin 'next-req-count k outs)
              (fq468-auth-queue-control-pin 'req-count-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-req-write k outs)
              (fq468-auth-queue-control-pin 'req-write-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-req-read k outs)
              (fq468-auth-queue-control-pin 'req-read-seen k outs))
       (equal (fq468-auth-request-write-pin 'pointer-seen k outs)
              (fq468-auth-queue-control-pin 'req-write-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-queue-control-pin fq468-auth-request-write-pin
                                    fq468-auth-queue-control-fsm-output-map
                                    fq468-auth-request-write-fsm-output-map)))))

(local (defthm fq468-auth-admission-is-the-write-gate
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-request-slot-clock k envs outs)
                  (fq468-clock (fq468-auth-service-edge-fsm-constraints) k envs outs))
             (equal (fq468-auth-queue-control-pin 'admit-seen k outs)
                    (if (and (equal (fq468-auth-request-write-pin 'lock-seen k outs) 1)
                             (equal (fq468-auth-request-write-pin 'fault-seen k outs) 0)
                             (< (fq468-auth-request-write-pin 'count-seen k outs) 64)
                             (equal (fq468-auth-request-write-pin 'valid-seen k outs) 1))
                        1 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-auth-service-accepts-a-model-request-when-locked-and-ready (base-cycle k))
                 (:instance fq468-auth-request-first-sample-has-no-override (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-auth-request-slot-clock fq468-auth-request-write-pin
                            fq468-auth-queue-control-pin fq468-outputs fq468-clock
                            fq468-auth-request-write-fsm-output-map fq468-auth-queue-control-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            acl2::take-of-1 svex-envlists-ovtestsimilar-is-an-equivalence
                            lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-healthy-clock-advances-the-physical-request-queue
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (wr (fq468-auth-queue-control-pin 'req-write-seen k outs))
         (rd (fq468-auth-queue-control-pin 'req-read-seen k outs))
         (push (fq468-auth-queue-control-pin 'admit-seen k outs))
         (pop (fq468-auth-queue-control-pin 'dispatch-seen k outs)))
    (implies (fq468-auth-healthy-queue-clock k envs outs)
             (and (equal (fq468-auth-queue-control-pin 'req-count-seen (+ 2 k) outs)
                         (+ (- count pop) push))
                  (equal (fq468-auth-queue-control-pin 'req-write-seen (+ 2 k) outs)
                         (fq468-service-queue-advance 6 wr push))
                  (equal (fq468-auth-queue-control-pin 'req-read-seen (+ 2 k) outs)
                         (fq468-service-queue-advance 6 rd pop)))))
  :hints (("Goal"
           :use (fq468-auth-request-order-phase-indices
                 (:instance fq468-g50-auth-service-transfers-advance-both-physical-queues
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-auth-healthy-queue-clock fq468-auth-queue-control-pin
                            fq468-service-queue-shape fq468-service-queue-legal-transfer
                            fq468-service-queue-advance fq468-outputs fq468-clock
                            fq468-auth-queue-control-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-request-slot-width
  (unsigned-byte-p 6 (fq468-service-queue-advance 6 pointer amount))
  :hints (("Goal" :in-theory (enable fq468-service-queue-advance bitops::unsigned-byte-p-of-loghead)))))

(local (defthm fq468-auth-request-selects-written-or-retained-rank
  (let* ((outs (fq468-outputs envs initst))
         (fifo (fq468-auth-request-write-pin 'fifo-seen k outs)))
    (implies (and (fq468-auth-request-slot-clock k envs outs)
                  (unsigned-4vec-p 1152 fifo) (unsigned-byte-p 6 slot)
                  (integerp (fq468-auth-request-cell-after-clock slot k outs)))
             (equal (fq468-auth-request-cell slot (fq468-auth-request-write-pin 'fifo-seen (+ 2 k) outs))
                    (fq468-auth-request-cell-after-clock slot k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-admission-writes-the-selected-request-address-slot
                   (hi (4vec->upper (fq468-auth-request-write-pin 'fifo-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-auth-request-write-pin 'fifo-seen k (fq468-outputs envs initst)))))
                 (:instance 4vec-elim (x (fq468-auth-request-write-pin 'fifo-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (unsigned-4vec-p fq468-auth-request-slot-correct)
                           (fq468-outputs fq468-auth-request-write-pin fq468-auth-request-slot-clock
                            fq468-auth-request-cell-after-clock fq468-auth-request-cell
                            unsigned-byte-p 4vec 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-request-ring-keeps-and-appends-addresses-in-admission-order
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (push (fq468-auth-queue-control-pin 'admit-seen k outs))
         (pop (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (retained (- count pop))
         (address (fq468-auth-request-write-pin 'address-seen k outs))
         (fifo (fq468-auth-request-write-pin 'fifo-seen k outs))
         (next (+ 2 k))
         (old-address (fq468-auth-request-address-at-rank (+ pop rank) k outs)))
    (implies (and (fq468-auth-healthy-queue-clock k envs outs)
                  (fq468-auth-request-slot-clock k envs outs)
                  (fq468-clock (fq468-auth-service-edge-fsm-constraints) k envs outs)
                  (unsigned-4vec-p 1152 fifo))
             (and (equal (fq468-auth-queue-control-pin 'req-count-seen next outs) (+ retained push))
                  (fq468-service-queue-shape 6
                    (fq468-auth-queue-control-pin 'req-count-seen next outs)
                    (fq468-auth-queue-control-pin 'req-write-seen next outs)
                    (fq468-auth-queue-control-pin 'req-read-seen next outs))
                  (implies (and (unsigned-byte-p 6 rank) (< rank retained) (integerp old-address))
                           (equal (fq468-auth-request-address-at-rank rank next outs) old-address))
                  (implies (equal push 1)
                           (equal (fq468-auth-request-address-at-rank retained next outs)
                                  (loghead 18 address))))))
  :hints (("Goal"
           :use (fq468-auth-healthy-clock-advances-the-physical-request-queue
                 fq468-auth-admission-is-the-write-gate
                 (:instance fq468-auth-request-ring-preserves-retained-positions
                   (count (fq468-auth-queue-control-pin 'req-count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-auth-queue-control-pin 'req-write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-auth-queue-control-pin 'req-read-seen k (fq468-outputs envs initst)))
                   (push (fq468-auth-queue-control-pin 'admit-seen k (fq468-outputs envs initst)))
                   (pop (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst))))
                 (:instance fq468-auth-request-ring-preserves-retained-positions
                   (count (fq468-auth-queue-control-pin 'req-count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-auth-queue-control-pin 'req-write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-auth-queue-control-pin 'req-read-seen k (fq468-outputs envs initst)))
                   (push (fq468-auth-queue-control-pin 'admit-seen k (fq468-outputs envs initst)))
                   (pop (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst)))
                   (rank 0))
                 (:instance fq468-auth-request-selects-written-or-retained-rank
                   (slot (fq468-service-queue-advance 6
                           (fq468-auth-queue-control-pin 'req-read-seen (+ 2 k) (fq468-outputs envs initst)) rank)))
                 (:instance fq468-auth-request-selects-written-or-retained-rank
                   (slot (fq468-service-queue-advance 6
                           (fq468-auth-queue-control-pin 'req-read-seen (+ 2 k) (fq468-outputs envs initst))
                           (- (fq468-auth-queue-control-pin 'req-count-seen k (fq468-outputs envs initst))
                              (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst)))))))
           :in-theory (e/d (fq468-auth-healthy-queue-clock fq468-auth-request-address-at-rank
                            fq468-auth-request-cell-after-clock)
                           (fq468-outputs fq468-auth-queue-control-pin fq468-auth-request-write-pin fq468-clock
                            fq468-service-queue-shape fq468-service-queue-legal-transfer fq468-service-queue-advance
                            fq468-auth-request-cell fq468-auth-request-slot-clock
                            unsigned-4vec-p unsigned-byte-p loghead))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-empty-service-head-loads-the-oldest-pending-address
  (let* ((outs (fq468-outputs envs initst))
         (fifo (fq468-auth-request-write-pin 'fifo-seen k outs))
         (address (fq468-auth-request-address-at-rank 0 k outs))
         (count (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (reader (fq468-auth-queue-control-pin 'req-read-seen k outs)))
    (implies (and (fq468-clock (fq468-auth-request-head-fsm-constraints) k envs outs)
                  (equal (fq468-auth-request-head-pin 'lock-seen k outs) 1)
                  (equal (fq468-auth-request-head-pin 'fault-seen k outs) 0)
                  (equal (fq468-auth-request-head-pin 'head-valid-seen k outs) 0)
                  (unsigned-byte-p 7 count) (< 0 count)
                  (unsigned-byte-p 6 reader)
                  (unsigned-4vec-p 1152 fifo) (integerp address))
             (equal (fq468-auth-request-head-pin 'head-seen (+ 2 k) outs) address)))
  :hints (("Goal"
           :use (fq468-auth-request-order-phase-indices
                 (:instance fq468-g50-auth-head-captures-the-address-at-the-physical-read-pointer
                   (base-cycle k) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-auth-request-write-pin 'fifo-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-auth-request-write-pin 'fifo-seen k (fq468-outputs envs initst)))))
                 (:instance 4vec-elim (x (fq468-auth-request-write-pin 'fifo-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-auth-request-address-at-rank fq468-auth-request-head-pin
                            fq468-auth-queue-control-pin fq468-auth-request-write-pin fq468-outputs fq468-clock
                            fq468-auth-request-head-fsm-output-map fq468-auth-request-write-fsm-output-map
                            fq468-auth-queue-control-fsm-output-map unsigned-4vec-p
                            fq468-service-queue-advance acl2::loghead-identity)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            unsigned-byte-p loghead 4vec 4vec-equal 4vec->upper 4vec->lower fq468-auth-request-cell
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
