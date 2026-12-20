(in-package "SV")

(include-book "kv-ddr-request-fifo-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-request-offer-hold-clock (k envs outs)
  (and (fq468-kv-ddr-request-destination-clock k envs outs)
       (not (fq468-kv-ddr-request-destination-advance k envs outs))
       (or (equal (fq468-kv-ddr-request-app-edge k envs) 0)
           (fq468-clock (fq468-kv-ddr-request-fifo-destination-ports-fsm-constraints) k envs outs))))

(local (defthm fq468-kv-ddr-request-no-app-edge-holds-the-output-register
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-ddr-request-destination-clock k envs outs)
                  (equal (fq468-kv-ddr-request-app-edge k envs) 0)
                  (unsigned-byte-p 318 (fq468-kv-ddr-request-destination-pin 'data-seen k outs)))
             (equal (fq468-kv-ddr-request-destination-pin 'data-seen (+ 2 k) outs)
                    (fq468-kv-ddr-request-destination-pin 'data-seen k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-request-fifo-keeps-data-without-an-app-edge
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-app-edge fq468-clock fq468-outputs fq468-projection-tile-pin
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-request-fifo-keeps-a-live-offer-without-an-app-transfer
  (let* ((outs (fq468-outputs envs initst))
         (packet (fq468-kv-ddr-request-destination-pin 'data-seen k outs)))
    (implies (and (fq468-kv-ddr-request-offer-hold-clock k envs outs)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 318 packet))
             (and (equal (fq468-kv-ddr-request-destination-pin 'valid-seen (+ 2 k) outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen (+ 2 k) outs) packet))))
  :hints (("Goal"
           :use (fq468-kv-ddr-request-no-app-edge-holds-the-output-register
                 fq468-g50-kv-request-destination-clock-updates-the-physical-control
                 fq468-g50-kv-request-destination-clock-retains-an-existing-offer)
           :in-theory
           (e/d (fq468-kv-ddr-request-offer-hold-clock fq468-kv-ddr-request-destination-advance)
                (fq468-outputs fq468-clock fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-app-edge
                 loghead unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-ddr-request-offer-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-ddr-request-offer-hold-clock k envs outs)
         (fq468-kv-ddr-request-offer-hold-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-kv-request-fifo-retains-live-offer-through-finite-app-backpressure
  (let* ((outs (fq468-outputs envs initst))
         (packet (fq468-kv-ddr-request-destination-pin 'data-seen k outs))
         (after (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (fq468-kv-ddr-request-offer-hold-window n k envs outs)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 318 packet))
             (and (equal (fq468-kv-ddr-request-destination-pin 'valid-seen after outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen after outs) packet))))
  :hints (("Goal"
           :induct (fq468-kv-ddr-request-offer-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-ddr-request-destination-pin
                               fq468-kv-ddr-request-offer-hold-clock unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-request-fifo-keeps-a-live-offer-without-an-app-transfer
           :do-not-induct t))
  :rule-classes nil)
