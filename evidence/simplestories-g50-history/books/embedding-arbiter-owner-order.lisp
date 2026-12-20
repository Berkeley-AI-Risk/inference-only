(in-package "SV")

(include-book "embedding-arbiter-owner-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-owner-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-model-owner-edge-fsm-output-map))) (nth k outs)))

(defund fq468-g50-owner-ring-ok (k outs)
  (fq468-owner-ring-ok (fq468-owner-pin 'count-seen k outs)
                       (fq468-owner-pin 'write-seen k outs)
                       (fq468-owner-pin 'read-seen k outs)
                       (fq468-owner-pin 'owners-seen k outs)))

(defund fq468-g50-owner-clock (k envs outs)
  (and (fq468-clock (fq468-model-owner-edge-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
       (equal (fq468-owner-pin 'rise-layer-seen (+ 1 k) outs)
              (fq468-owner-pin 'layer-seen k outs))
       (equal (fq468-owner-pin 'rise-push-seen (+ 1 k) outs)
              (fq468-owner-pin 'push-seen k outs))
       (equal (fq468-owner-pin 'rise-pop-seen (+ 1 k) outs)
              (fq468-owner-pin 'pop-seen k outs))
       (unsigned-byte-p 1 (fq468-owner-pin 'layer-seen k outs))
       (fq468-owner-transfers-ok (fq468-owner-pin 'count-seen k outs)
                                 (fq468-owner-pin 'push-seen k outs)
                                 (fq468-owner-pin 'pop-seen k outs))))

(local (defthm fq468-owner-phase-index
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-owner-ring-is-empty-after-board-reset
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-clock (fq468-model-owner-edge-fsm-constraints) k envs outs)
                  (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 0))
             (and (fq468-g50-owner-ring-ok (+ 2 k) outs)
                  (equal (fq468-owner-pin 'count-seen (+ 2 k) outs) 0))))
  :hints (("Goal"
           :use (fq468-owner-phase-index
                 (:instance fq468-g50-model-owner-ring-starts-empty-on-board-reset
                    (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-owner-pin fq468-g50-owner-ring-ok
                            fq468-owner-ring-ok fq468-owner-slot)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-owner-current-and-next-probes-share-the-same-registers
  (and (equal (fq468-owner-pin 'next-count k outs) (fq468-owner-pin 'count-seen k outs))
       (equal (fq468-owner-pin 'next-write k outs) (fq468-owner-pin 'write-seen k outs))
       (equal (fq468-owner-pin 'next-read k outs) (fq468-owner-pin 'read-seen k outs))
       (equal (fq468-owner-pin 'next-owners k outs) (fq468-owner-pin 'owners-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-owner-pin fq468-model-owner-edge-fsm-output-map)))))

(local (defthm fq468-owner-observed-ring-transition
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-owner-pin 'count-seen k outs))
         (wr (fq468-owner-pin 'write-seen k outs))
         (rd (fq468-owner-pin 'read-seen k outs))
         (owners (fq468-owner-pin 'owners-seen k outs))
         (push (fq468-owner-pin 'push-seen k outs))
         (pop (fq468-owner-pin 'pop-seen k outs))
         (layer (fq468-owner-pin 'layer-seen k outs)))
    (implies (and (fq468-g50-owner-ring-ok k outs) (fq468-g50-owner-clock k envs outs))
             (and (equal (fq468-owner-pin 'count-seen (+ 2 k) outs) (+ (- count pop) push))
                  (equal (fq468-owner-pin 'write-seen (+ 2 k) outs) (fq468-owner-slot wr push))
                  (equal (fq468-owner-pin 'read-seen (+ 2 k) outs) (fq468-owner-slot rd pop))
                  (equal (fq468-owner-pin 'owners-seen (+ 2 k) outs)
                         (if (equal push 1) (fq468-owner-store owners wr layer) owners)))))
  :hints (("Goal"
           :use (fq468-owner-phase-index
                 (:instance fq468-g50-model-owner-ring-records-the-accepted-request-owner
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-owner-pin fq468-g50-owner-ring-ok
                            fq468-owner-ring-ok fq468-owner-transfers-ok fq468-owner-slot
                            fq468-owner-store fq468-g50-owner-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar
                            lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

; The output bit at retained rank I describes the same request as rank
; I+POP in the prior ring. If PUSH occurs, only the new tail changes owner.
(defthm fq468-g50-owner-ring-keeps-and-appends-in-request-order
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-owner-pin 'count-seen k outs))
         (rd (fq468-owner-pin 'read-seen k outs))
         (owners (fq468-owner-pin 'owners-seen k outs))
         (push (fq468-owner-pin 'push-seen k outs))
         (pop (fq468-owner-pin 'pop-seen k outs))
         (layer (fq468-owner-pin 'layer-seen k outs))
         (next-rd (fq468-owner-pin 'read-seen (+ 2 k) outs))
         (next-owners (fq468-owner-pin 'owners-seen (+ 2 k) outs)))
    (implies (and (fq468-g50-owner-ring-ok k outs) (fq468-g50-owner-clock k envs outs))
             (and (fq468-g50-owner-ring-ok (+ 2 k) outs)
                  (implies (and (unsigned-byte-p 4 offset) (< offset (- count pop)))
                           (equal (logbitp (fq468-owner-slot next-rd offset) next-owners)
                                  (logbitp (fq468-owner-slot rd (+ pop offset)) owners)))
                  (implies (equal push 1)
                           (equal (logbitp (fq468-owner-slot next-rd (- count pop)) next-owners)
                                  (equal layer 1))))))
  :hints (("Goal"
           :use (fq468-owner-observed-ring-transition
                 (:instance fq468-owner-ring-keeps-every-retained-owner-in-order
                   (count (fq468-owner-pin 'count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-owner-pin 'write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-owner-pin 'read-seen k (fq468-outputs envs initst)))
                   (owners (fq468-owner-pin 'owners-seen k (fq468-outputs envs initst)))
                   (push (fq468-owner-pin 'push-seen k (fq468-outputs envs initst)))
                   (pop (fq468-owner-pin 'pop-seen k (fq468-outputs envs initst)))
                   (layer (fq468-owner-pin 'layer-seen k (fq468-outputs envs initst))))
                 (:instance fq468-owner-ring-appends-the-accepted-request-owner
                   (count (fq468-owner-pin 'count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-owner-pin 'write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-owner-pin 'read-seen k (fq468-outputs envs initst)))
                   (owners (fq468-owner-pin 'owners-seen k (fq468-outputs envs initst)))
                   (pop (fq468-owner-pin 'pop-seen k (fq468-outputs envs initst)))
                   (layer (fq468-owner-pin 'layer-seen k (fq468-outputs envs initst))))
                 (:instance fq468-owner-ring-transition-preserves-the-pointer-shape
                   (count (fq468-owner-pin 'count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-owner-pin 'write-seen k (fq468-outputs envs initst)))
                   (rd (fq468-owner-pin 'read-seen k (fq468-outputs envs initst)))
                   (owners (fq468-owner-pin 'owners-seen k (fq468-outputs envs initst)))
                   (push (fq468-owner-pin 'push-seen k (fq468-outputs envs initst)))
                   (pop (fq468-owner-pin 'pop-seen k (fq468-outputs envs initst)))
                   (layer (fq468-owner-pin 'layer-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-g50-owner-ring-ok fq468-g50-owner-clock)
                           (fq468-outputs fq468-owner-pin fq468-owner-ring-ok fq468-owner-slot
                            fq468-owner-store fq468-owner-transfers-ok fq468-clock unsigned-byte-p logbitp))
           :do-not-induct t))
  :rule-classes nil)
