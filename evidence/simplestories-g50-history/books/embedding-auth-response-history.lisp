(in-package "SV")

(include-book "embedding-auth-response-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-auth-response-history-clock (k envs outs)
  (and (fq468-auth-healthy-queue-clock k envs outs)
       (fq468-auth-response-tag-clock k envs outs)
       (unsigned-4vec-p 96 (fq468-auth-response-pin 'fifo-seen k outs))))

(defund fq468-auth-response-is-pending (rank tag k outs)
  (and (unsigned-byte-p 5 rank)
       (< rank (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
       (unsigned-byte-p 3 tag)
       (equal (fq468-auth-response-tag-at-rank rank k outs) tag)))

(defun fq468-auth-response-rank-after (n k rank outs)
  (if (zp n)
      rank
    (fq468-auth-response-rank-after (1- n) (+ 2 k)
      (- rank (fq468-auth-queue-control-pin 'retire-seen k outs)) outs)))

(defun fq468-auth-response-survives (n k rank envs outs)
  (if (zp n)
      t
    (let ((retire (fq468-auth-queue-control-pin 'retire-seen k outs)))
      (and (fq468-auth-response-history-clock k envs outs)
           (<= retire rank)
           (fq468-auth-response-survives (1- n) (+ 2 k) (- rank retire) envs outs)))))

(local (defthm fq468-auth-response-history-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-auth-response-rank-counter-follows-physical-transfers
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs))
         (dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs)))
    (implies (fq468-auth-response-history-clock k envs outs)
             (equal (fq468-auth-queue-control-pin 'rsp-count-seen (+ 2 k) outs)
                    (+ (- count retire) dispatch))))
  :hints (("Goal"
           :use (fq468-auth-response-history-phase-indices
                 (:instance fq468-g50-auth-service-transfers-advance-both-physical-queues
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-auth-response-history-clock fq468-auth-healthy-queue-clock
                            fq468-auth-queue-control-pin fq468-auth-queue-control-fsm-output-map
                            fq468-service-queue-shape fq468-service-queue-legal-transfer fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p unsigned-4vec-p fq468-auth-response-pin fq468-auth-response-tag-clock))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-a-qualified-dispatch-appends-its-source-tag
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'rsp-count-seen k outs))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs))
         (bank (fq468-auth-response-pin 'bank-seen k outs))
         (metadata (fq468-auth-response-pin 'metadata-seen k outs)))
    (implies (and (fq468-auth-response-history-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1))
             (fq468-auth-response-is-pending (- count retire) (logapp 2 bank metadata) (+ 2 k) outs)))
  :hints (("Goal"
           :use (fq468-auth-response-rank-counter-follows-physical-transfers
                 (:instance fq468-g50-response-ring-keeps-and-appends-tags-in-dispatch-order (rank 0)))
           :in-theory (e/d (fq468-auth-response-history-clock fq468-auth-healthy-queue-clock
                            fq468-auth-response-is-pending fq468-auth-response-tag-clock
                            fq468-service-queue-shape fq468-service-queue-legal-transfer
                            unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-auth-queue-control-pin fq468-auth-response-pin
                            fq468-auth-response-tag-at-rank fq468-clock unsigned-4vec-p logapp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-a-surviving-tag-advances-toward-the-response-head
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs)))
    (implies (and (fq468-auth-response-history-clock k envs outs)
                  (fq468-auth-response-is-pending rank tag k outs)
                  (<= retire rank))
             (fq468-auth-response-is-pending (- rank retire) tag (+ 2 k) outs)))
  :hints (("Goal"
           :use (fq468-auth-response-rank-counter-follows-physical-transfers
                 (:instance fq468-g50-response-ring-keeps-and-appends-tags-in-dispatch-order
                   (rank (- rank (fq468-auth-queue-control-pin 'retire-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-auth-response-history-clock fq468-auth-healthy-queue-clock
                            fq468-auth-response-is-pending fq468-service-queue-shape
                            fq468-service-queue-legal-transfer unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-auth-queue-control-pin fq468-auth-response-pin
                            fq468-auth-response-tag-at-rank fq468-auth-response-tag-clock fq468-clock unsigned-4vec-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-a-pending-tag-is-stable-during-response-survival
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-response-is-pending rank tag k outs)
                  (fq468-auth-response-survives n k rank envs outs))
             (fq468-auth-response-is-pending (fq468-auth-response-rank-after n k rank outs) tag
                                            (fq468-after-clocks n k) outs)))
  :hints (("Goal" :induct (fq468-auth-response-survives n k rank envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-auth-response-rank-after fq468-auth-response-survives fq468-after-clocks)
                           (fq468-outputs fq468-auth-queue-control-pin fq468-auth-response-is-pending
                            fq468-auth-response-history-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-a-surviving-tag-advances-toward-the-response-head))
  :rule-classes nil))

(local (defthm fq468-a-defined-head-tag-drives-the-physical-response-source
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-response-history-clock k envs outs)
                  (fq468-auth-response-is-pending 0 tag k outs))
             (equal (fq468-auth-response-pin 'source k outs) tag)))
  :hints (("Goal"
           :use ((:instance fq468-g50-auth-response-source-follows-the-physical-head-tag
                   (base-cycle k)
                   (hi (4vec->upper (fq468-auth-response-pin 'fifo-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-auth-response-pin 'fifo-seen k (fq468-outputs envs initst)))))
                 (:instance 4vec-elim (x (fq468-auth-response-pin 'fifo-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-auth-response-history-clock fq468-auth-response-is-pending
                            fq468-auth-response-tag-clock fq468-auth-healthy-queue-clock
                            fq468-auth-response-tag-at-rank fq468-service-queue-shape fq468-service-queue-advance
                            fq468-auth-response-pin fq468-auth-queue-control-pin fq468-outputs fq468-clock
                            fq468-auth-response-source-edge-fsm-output-map fq468-auth-queue-control-fsm-output-map
                            unsigned-4vec-p acl2::loghead-identity)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            unsigned-byte-p loghead 4vec 4vec-equal 4vec->upper 4vec->lower
                            fq468-auth-response-source-cell))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-a-tracked-dispatch-selects-its-own-response-source-at-the-head
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 k))
         (end (fq468-after-clocks n first))
         (rank (- (fq468-auth-queue-control-pin 'rsp-count-seen k outs)
                  (fq468-auth-queue-control-pin 'retire-seen k outs)))
         (tag (logapp 2 (fq468-auth-response-pin 'bank-seen k outs)
                        (fq468-auth-response-pin 'metadata-seen k outs))))
    (implies (and (fq468-auth-response-history-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1)
                  (fq468-auth-response-survives n first rank envs outs)
                  (equal (fq468-auth-response-rank-after n first rank outs) 0)
                  (fq468-auth-response-history-clock end envs outs))
             (equal (fq468-auth-response-pin 'source end outs) tag)))
  :hints (("Goal"
           :use (fq468-a-qualified-dispatch-appends-its-source-tag
                 (:instance fq468-a-defined-head-tag-drives-the-physical-response-source
                   (k (fq468-after-clocks n (+ 2 k)))
                   (tag (logapp 2 (fq468-auth-response-pin 'bank-seen k (fq468-outputs envs initst))
                                  (fq468-auth-response-pin 'metadata-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-a-pending-tag-is-stable-during-response-survival
                   (k (+ 2 k))
                   (rank (- (fq468-auth-queue-control-pin 'rsp-count-seen k (fq468-outputs envs initst))
                            (fq468-auth-queue-control-pin 'retire-seen k (fq468-outputs envs initst))))
                   (tag (logapp 2 (fq468-auth-response-pin 'bank-seen k (fq468-outputs envs initst))
                                  (fq468-auth-response-pin 'metadata-seen k (fq468-outputs envs initst))))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin fq468-auth-response-pin
                               fq468-auth-response-history-clock fq468-auth-response-rank-after
                               fq468-auth-response-survives fq468-auth-response-is-pending logapp)
           :do-not-induct t))
  :rule-classes nil)
