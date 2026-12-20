(in-package "SV")

(include-book "embedding-auth-response-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-queue-order-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-auth-queue-control-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-queue-control-fsm-output-map))) (nth k outs)))

(defund fq468-auth-healthy-queue-clock (k envs outs)
  (let ((admit (fq468-auth-queue-control-pin 'admit-seen k outs))
        (dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs))
        (retire (fq468-auth-queue-control-pin 'retire-seen k outs))
        (req-count (fq468-auth-queue-control-pin 'req-count-seen k outs))
        (rsp-count (fq468-auth-queue-control-pin 'rsp-count-seen k outs)))
    (and (fq468-clock (fq468-auth-queue-control-fsm-constraints) k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (equal (fq468-auth-queue-control-pin 'fault-seen k outs) 0)
         (equal (fq468-auth-queue-control-pin 'rise-fault-seen (+ 1 k) outs) 0)
         (equal (fq468-auth-queue-control-pin 'protocol-seen k outs) 0)
         (equal (fq468-auth-queue-control-pin 'rise-protocol-seen (+ 1 k) outs) 0)
         (equal (fq468-auth-queue-control-pin 'rise-admit-seen (+ 1 k) outs) admit)
         (equal (fq468-auth-queue-control-pin 'rise-dispatch-seen (+ 1 k) outs) dispatch)
         (equal (fq468-auth-queue-control-pin 'rise-retire-seen (+ 1 k) outs) retire)
         (fq468-service-queue-shape 6 req-count
           (fq468-auth-queue-control-pin 'req-write-seen k outs)
           (fq468-auth-queue-control-pin 'req-read-seen k outs))
         (fq468-service-queue-shape 5 rsp-count
           (fq468-auth-queue-control-pin 'rsp-write-seen k outs)
           (fq468-auth-queue-control-pin 'rsp-read-seen k outs))
         (fq468-service-queue-legal-transfer 6 req-count admit dispatch)
         (fq468-service-queue-legal-transfer 5 rsp-count dispatch retire))))

(defund fq468-auth-response-tag-at-rank (rank k outs)
  (fq468-auth-response-source-cell
   (fq468-service-queue-advance 5 (fq468-auth-queue-control-pin 'rsp-read-seen k outs) rank)
   (fq468-auth-response-pin 'fifo-seen k outs)))

(local (defthm fq468-auth-response-queue-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-auth-response-slot-width
  (unsigned-byte-p 5 (fq468-service-queue-advance 5 pointer amount))
  :hints (("Goal" :in-theory (enable fq468-service-queue-advance bitops::unsigned-byte-p-of-loghead)))))

(local (defthm fq468-auth-response-control-probes-agree
  (and (equal (fq468-auth-queue-control-pin 'next-rsp-count k outs)
              (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-rsp-write k outs)
              (fq468-auth-queue-control-pin 'rsp-write-seen k outs))
       (equal (fq468-auth-queue-control-pin 'next-rsp-read k outs)
              (fq468-auth-queue-control-pin 'rsp-read-seen k outs))
       (equal (fq468-auth-response-pin 'write-seen k outs)
              (fq468-auth-queue-control-pin 'rsp-write-seen k outs))
       (equal (fq468-auth-response-pin 'dispatch-seen k outs)
              (fq468-auth-queue-control-pin 'dispatch-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-queue-control-pin fq468-auth-response-pin
                                    fq468-auth-queue-control-fsm-output-map
                                    fq468-auth-response-source-edge-fsm-output-map)))))

(local (defthm fq468-auth-healthy-clock-advances-the-physical-response-queue
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
         (wr (fq468-auth-queue-control-pin 'rsp-write-seen k outs))
         (rd (fq468-auth-queue-control-pin 'rsp-read-seen k outs))
         (push (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (pop (fq468-auth-queue-control-pin 'retire-seen k outs)))
    (implies (fq468-auth-healthy-queue-clock k envs outs)
             (and (equal (fq468-auth-queue-control-pin 'rsp-count-seen (+ 2 k) outs)
                         (+ (- count pop) push))
                  (equal (fq468-auth-queue-control-pin 'rsp-write-seen (+ 2 k) outs)
                         (fq468-service-queue-advance 5 wr push))
                  (equal (fq468-auth-queue-control-pin 'rsp-read-seen (+ 2 k) outs)
                         (fq468-service-queue-advance 5 rd pop)))))
  :hints (("Goal"
           :use (fq468-auth-response-queue-phase-indices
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

(local (defthm fq468-auth-response-selects-written-or-retained-rank
  (let* ((outs (fq468-outputs envs initst))
         (fifo (fq468-auth-response-pin 'fifo-seen k outs)))
    (implies (and (fq468-auth-response-tag-clock k envs outs)
                  (unsigned-4vec-p 96 fifo) (unsigned-byte-p 5 slot)
                  (integerp (fq468-auth-response-tag-after-clock slot k outs)))
             (equal (fq468-auth-response-source-cell slot (fq468-auth-response-pin 'fifo-seen (+ 2 k) outs))
                    (fq468-auth-response-tag-after-clock slot k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-dispatch-writes-the-selected-response-tag-slot
                   (hi (4vec->upper (fq468-auth-response-pin 'fifo-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-auth-response-pin 'fifo-seen k (fq468-outputs envs initst)))))
                 (:instance 4vec-elim (x (fq468-auth-response-pin 'fifo-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (unsigned-4vec-p fq468-auth-response-slot-correct)
                           (fq468-outputs fq468-auth-response-pin fq468-auth-response-tag-clock
                            fq468-auth-response-tag-after-clock fq468-auth-response-source-cell
                            unsigned-byte-p 4vec 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-response-ring-keeps-and-appends-tags-in-dispatch-order
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
         (push (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (pop (fq468-auth-queue-control-pin 'retire-seen k outs))
         (retained (- count pop))
         (bank (fq468-auth-response-pin 'bank-seen k outs))
         (metadata (fq468-auth-response-pin 'metadata-seen k outs))
         (fifo (fq468-auth-response-pin 'fifo-seen k outs))
         (next (+ 2 k))
         (old-tag (fq468-auth-response-tag-at-rank (+ pop rank) k outs)))
    (implies (and (fq468-auth-healthy-queue-clock k envs outs)
                  (fq468-auth-response-tag-clock k envs outs)
                  (unsigned-4vec-p 96 fifo))
             (and (fq468-service-queue-shape 5
                    (fq468-auth-queue-control-pin 'rsp-count-seen next outs)
                    (fq468-auth-queue-control-pin 'rsp-write-seen next outs)
                    (fq468-auth-queue-control-pin 'rsp-read-seen next outs))
                  (implies (and (unsigned-byte-p 5 rank) (< rank retained) (integerp old-tag))
                           (equal (fq468-auth-response-tag-at-rank rank next outs) old-tag))
                  (implies (equal push 1)
                           (equal (fq468-auth-response-tag-at-rank retained next outs)
                                  (logapp 2 bank metadata))))))
  :hints (("Goal"
           :use (fq468-auth-healthy-clock-advances-the-physical-response-queue
                 (:instance fq468-auth-response-ring-preserves-retained-positions
                   (count (fq468-auth-queue-control-pin 'rsp-count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-auth-queue-control-pin 'rsp-write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-auth-queue-control-pin 'rsp-read-seen k (fq468-outputs envs initst)))
                   (push (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst)))
                   (pop (fq468-auth-queue-control-pin 'retire-seen k (fq468-outputs envs initst))))
                 (:instance fq468-auth-response-ring-preserves-retained-positions
                   (count (fq468-auth-queue-control-pin 'rsp-count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-auth-queue-control-pin 'rsp-write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-auth-queue-control-pin 'rsp-read-seen k (fq468-outputs envs initst)))
                   (push (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst)))
                   (pop (fq468-auth-queue-control-pin 'retire-seen k (fq468-outputs envs initst)))
                   (rank 0))
                 (:instance fq468-auth-response-selects-written-or-retained-rank
                   (slot (fq468-service-queue-advance 5
                           (fq468-auth-queue-control-pin 'rsp-read-seen (+ 2 k) (fq468-outputs envs initst)) rank)))
                 (:instance fq468-auth-response-selects-written-or-retained-rank
                   (slot (fq468-service-queue-advance 5
                           (fq468-auth-queue-control-pin 'rsp-read-seen (+ 2 k) (fq468-outputs envs initst))
                           (- (fq468-auth-queue-control-pin 'rsp-count-seen k (fq468-outputs envs initst))
                              (fq468-auth-queue-control-pin 'retire-seen k (fq468-outputs envs initst)))))))
           :in-theory (e/d (fq468-auth-healthy-queue-clock fq468-auth-response-tag-at-rank
                            fq468-auth-response-tag-after-clock)
                           (fq468-outputs fq468-auth-queue-control-pin fq468-auth-response-pin fq468-clock
                            fq468-service-queue-shape fq468-service-queue-legal-transfer fq468-service-queue-advance
                            fq468-auth-response-source-cell fq468-auth-response-tag-clock
                            unsigned-4vec-p unsigned-byte-p logapp))
           :do-not-induct t))
  :rule-classes nil)
