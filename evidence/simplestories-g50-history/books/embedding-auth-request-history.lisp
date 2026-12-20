(in-package "SV")

(include-book "embedding-auth-request-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-request-head-valid"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-auth-head-valid-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-request-head-valid-fsm-output-map))) (nth k outs)))

(defund fq468-auth-request-history-clock (k envs outs)
  (let ((count (fq468-auth-queue-control-pin 'req-count-seen k outs))
        (load-head (fq468-auth-request-head-pin 'load-head k outs)))
    (and (fq468-auth-healthy-queue-clock k envs outs)
         (fq468-auth-request-slot-clock k envs outs)
         (fq468-clock (fq468-auth-service-edge-fsm-constraints) k envs outs)
         (fq468-clock (fq468-auth-request-head-fsm-constraints) k envs outs)
         (fq468-clock (fq468-auth-request-head-valid-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 (fq468-auth-request-head-pin 'lock-seen k outs))
         (unsigned-byte-p 1 (fq468-auth-request-head-pin 'head-valid-seen k outs))
         (equal (fq468-auth-head-valid-pin 'rise-load-seen (+ 1 k) outs) load-head)
         (unsigned-4vec-p 1152 (fq468-auth-request-write-pin 'fifo-seen k outs))
         (implies (< 0 count)
                  (unsigned-byte-p 18 (fq468-auth-request-address-at-rank 0 k outs))))))

(defund fq468-auth-request-head-agrees (k outs)
  (let ((valid (fq468-auth-request-head-pin 'head-valid-seen k outs))
        (head (fq468-auth-request-head-pin 'head-seen k outs)))
    (and (unsigned-byte-p 1 valid)
         (implies (equal valid 1)
                  (and (< 0 (fq468-auth-queue-control-pin 'req-count-seen k outs))
                       (unsigned-byte-p 18 head)
                       (equal head (fq468-auth-request-address-at-rank 0 k outs)))))))

(local (defthm fq468-auth-request-history-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-auth-request-history-probes-agree
  (and (equal (fq468-auth-head-valid-pin 'next-valid k outs)
              (fq468-auth-request-head-pin 'head-valid-seen k outs))
       (equal (fq468-auth-head-valid-pin 'valid-seen k outs)
              (fq468-auth-request-head-pin 'head-valid-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-head-valid k outs)
              (fq468-auth-request-head-pin 'head-valid-seen k outs))
       (equal (fq468-auth-request-head-pin 'next-head k outs)
              (fq468-auth-request-head-pin 'head-seen k outs))
       (equal (fq468-auth-head-valid-pin 'load-seen k outs)
              (fq468-auth-request-head-pin 'load-head k outs))
       (equal (fq468-auth-head-valid-pin 'fault-seen k outs)
              (fq468-auth-queue-control-pin 'fault-seen k outs))
       (equal (fq468-auth-head-valid-pin 'rise-fault-seen k outs)
              (fq468-auth-queue-control-pin 'rise-fault-seen k outs))
       (equal (fq468-auth-head-valid-pin 'dispatch-seen k outs)
              (fq468-auth-queue-control-pin 'dispatch-seen k outs))
       (equal (fq468-auth-head-valid-pin 'rise-dispatch-seen k outs)
              (fq468-auth-queue-control-pin 'rise-dispatch-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-head-valid-pin fq468-auth-queue-control-pin
                                    fq468-auth-request-head-pin
                                    fq468-auth-request-head-valid-fsm-output-map
                                    fq468-auth-queue-control-fsm-output-map
                                    fq468-auth-request-head-fsm-output-map)))))

(local (defthm fq468-qualified-clock-updates-service-request-head-validity
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (count (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (lock (fq468-auth-request-head-pin 'lock-seen k outs))
         (valid (fq468-auth-request-head-pin 'head-valid-seen k outs)))
    (implies (fq468-auth-request-history-clock k envs outs)
             (and (implies (equal dispatch 1) (equal valid 1))
                  (equal (fq468-auth-request-head-pin 'head-valid-seen (+ 2 k) outs)
                         (cond ((equal dispatch 1) 0)
                               ((and (equal lock 1) (< 0 count)) 1)
                               (t valid))))))
  :hints (("Goal"
           :use (fq468-auth-request-history-phase-indices
                 (:instance fq468-g50-request-head-valid-follows-load-and-dispatch
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-empty-request-head-cannot-dispatch (base-cycle k))
                 (:instance fq468-g50-auth-service-loads-only-a-pending-request-into-an-empty-head
                   (base-cycle k)))
           :in-theory (e/d (fq468-auth-request-history-clock fq468-auth-healthy-queue-clock
                            fq468-auth-head-valid-pin fq468-auth-request-head-pin fq468-auth-queue-control-pin
                            fq468-auth-request-head-valid-fsm-output-map fq468-auth-request-head-fsm-output-map
                            fq468-auth-queue-control-fsm-output-map fq468-service-queue-shape
                            fq468-service-queue-legal-transfer fq468-outputs fq468-clock
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-auth-request-address-at-rank fq468-auth-request-slot-clock unsigned-4vec-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-qualified-clock-loads-or-retains-the-registered-address
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-auth-request-head-pin 'head-seen k outs))
         (valid (fq468-auth-request-head-pin 'head-valid-seen k outs))
         (lock (fq468-auth-request-head-pin 'lock-seen k outs))
         (count (fq468-auth-queue-control-pin 'req-count-seen k outs)))
    (implies (fq468-auth-request-history-clock k envs outs)
             (and (implies (and (equal valid 1) (unsigned-byte-p 18 head))
                           (equal (fq468-auth-request-head-pin 'head-seen (+ 2 k) outs) head))
                  (implies (and (equal valid 0) (equal lock 1) (< 0 count))
                           (equal (fq468-auth-request-head-pin 'head-seen (+ 2 k) outs)
                                  (fq468-auth-request-address-at-rank 0 k outs))))))
  :hints (("Goal"
           :use (fq468-auth-request-history-phase-indices
                 fq468-g50-empty-service-head-loads-the-oldest-pending-address
                 (:instance fq468-g50-auth-registered-request-address-holds-without-a-head-load
                   (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-auth-request-history-clock fq468-auth-healthy-queue-clock
                            fq468-auth-request-head-pin fq468-auth-queue-control-pin
                            fq468-auth-request-head-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            fq468-outputs fq468-clock fq468-service-queue-shape)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-auth-request-address-at-rank unsigned-byte-p unsigned-4vec-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-reset-starts-the-request-head-invariant
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-clock (fq468-auth-queue-control-fsm-constraints) k envs outs)
                  (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 0))
             (fq468-auth-request-head-agrees (+ 2 k) outs)))
  :hints (("Goal"
           :use (fq468-auth-request-history-phase-indices
                 (:instance fq468-g50-auth-service-reset-clears-the-queues-and-request-head-valid
                   (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-auth-request-head-agrees fq468-auth-request-head-pin fq468-outputs fq468-clock
                            fq468-auth-request-head-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-request-head-keeps-the-oldest-pending-address
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-request-history-clock k envs outs)
                  (fq468-auth-request-head-agrees k outs))
             (and (fq468-auth-request-head-agrees (+ 2 k) outs)
                  (implies (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1)
                           (and (equal (fq468-auth-request-head-pin 'head-valid-seen k outs) 1)
                                (equal (fq468-auth-request-head-pin 'head-seen k outs)
                                       (fq468-auth-request-address-at-rank 0 k outs)))))))
  :hints (("Goal"
           :use (fq468-qualified-clock-updates-service-request-head-validity
                 fq468-qualified-clock-loads-or-retains-the-registered-address
                 (:instance fq468-g50-request-ring-keeps-and-appends-addresses-in-admission-order (rank 0)))
           :in-theory (e/d (fq468-auth-request-head-agrees fq468-auth-request-history-clock
                            fq468-auth-healthy-queue-clock fq468-service-queue-shape
                            fq468-service-queue-legal-transfer unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-auth-request-head-pin fq468-auth-queue-control-pin
                            fq468-clock fq468-auth-request-slot-clock fq468-auth-head-valid-pin
                            fq468-auth-request-address-at-rank fq468-service-queue-advance unsigned-4vec-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-auth-request-history-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-auth-request-history-clock k envs outs)
         (fq468-auth-request-history-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-request-head-invariant-holds-through-qualified-history
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-request-head-agrees k outs)
                  (fq468-auth-request-history-window n k envs outs))
             (fq468-auth-request-head-agrees (fq468-after-clocks n k) outs)))
  :hints (("Goal" :induct (fq468-auth-request-history-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-auth-request-history-window fq468-after-clocks)
                           (fq468-outputs fq468-auth-request-history-clock fq468-auth-request-head-agrees))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-request-head-keeps-the-oldest-pending-address))
  :rule-classes nil)
