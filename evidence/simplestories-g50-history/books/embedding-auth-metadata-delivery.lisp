(in-package "SV")

(include-book "embedding-auth-metadata-capture"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-metadata-retention"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-metadata-latch-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-metadata-retention-fsm-output-map))) (nth k outs)))

(defund fq468-metadata-route-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-metadata-edge-fsm-output-map))) (nth k outs)))

(defund fq468-metadata-latch-clock (k envs outs)
  (and (fq468-clock (fq468-auth-metadata-retention-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
       (equal (fq468-metadata-latch-pin 'fault-seen k outs) 0)
       (equal (fq468-metadata-latch-pin 'rise-fault-seen (+ 1 k) outs) 0)))

(defund fq468-metadata-stall-clock (k envs outs)
  (let ((lock (fq468-metadata-latch-pin 'lock-seen k outs))
        (pending (fq468-metadata-latch-pin 'pending-seen k outs))
        (source (fq468-metadata-latch-pin 'source-seen k outs))
        (ready (fq468-metadata-latch-pin 'ready-seen k outs)))
    (and (fq468-metadata-latch-clock k envs outs)
         (equal (fq468-metadata-latch-pin 'load-metadata-seen k outs) 0)
         (unsigned-byte-p 1 lock) (unsigned-byte-p 6 pending)
         (unsigned-byte-p 3 source) (unsigned-byte-p 1 ready)
         (or (equal lock 0) (equal pending 0) (not (logbitp 2 source)) (equal ready 0)))))

(defun fq468-metadata-stall-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-metadata-stall-clock k envs outs)
         (fq468-metadata-stall-window (1- n) (+ 2 k) envs outs))))

(defund fq468-metadata-service-takes-result (k envs outs)
  (let ((pending (fq468-metadata-route-pin 'pending-seen k outs))
        (source (fq468-metadata-route-pin 'source-seen k outs)))
    (and (fq468-clock (fq468-auth-metadata-edge-fsm-constraints) k envs outs)
         (equal (fq468-metadata-route-pin 'lock-seen k outs) 1)
         (equal (fq468-metadata-route-pin 'fault-seen k outs) 0)
         (unsigned-byte-p 6 pending) (< 0 pending)
         (unsigned-byte-p 3 source) (logbitp 2 source)
         (equal (fq468-metadata-route-pin 'ready-seen k outs) 1))))

(local (defthm fq468-metadata-delivery-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-metadata-route-has-no-override-at-its-single-sample
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-metadata-data-and-valid-probes-agree
  (and (equal (fq468-auth-rom-pin 'data k outs) (fq468-metadata-latch-pin 'data-seen k outs))
       (equal (fq468-metadata-latch-pin 'next-data k outs)
              (fq468-metadata-latch-pin 'data-seen k outs))
       (equal (fq468-metadata-latch-pin 'next-valid k outs)
              (fq468-metadata-latch-pin 'valid-seen k outs))
       (equal (fq468-metadata-route-pin 'data-seen k outs)
              (fq468-metadata-latch-pin 'data-seen k outs))
       (equal (fq468-metadata-route-pin 'valid-seen k outs)
              (fq468-metadata-latch-pin 'valid-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-auth-rom-pin fq468-metadata-latch-pin fq468-metadata-route-pin
                                    fq468-auth-metadata-rom-fsm-output-map
                                    fq468-auth-metadata-edge-fsm-output-map
                                    fq468-auth-metadata-retention-fsm-output-map)))))

(local (defthm fq468-admitted-embedding-word-starts-a-live-metadata-latch
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-rom-request k envs outs)
                  (fq468-metadata-latch-clock k envs outs))
             (equal (fq468-metadata-latch-pin 'valid-seen (+ 2 k) outs) 1)))
  :hints (("Goal"
           :use (fq468-metadata-delivery-phase-indices
                 fq468-g50-admitted-embedding-header-loads-the-pinned-model-word
                 (:instance fq468-g50-admitted-metadata-load-starts-a-valid-response
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-auth-rom-request fq468-auth-rom-pin
                            fq468-metadata-latch-clock fq468-metadata-latch-pin
                            fq468-auth-metadata-rom-fsm-output-map fq468-auth-metadata-retention-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-auth-rom-suffix-at fq468-auth-expand-metadata logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-one-stall-retains-the-loaded-metadata-latch
  (let* ((outs (fq468-outputs envs initst))
         (data (fq468-metadata-latch-pin 'data-seen k outs)))
    (implies (and (fq468-metadata-stall-clock k envs outs)
                  (equal (fq468-metadata-latch-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 192 data))
             (and (equal (fq468-metadata-latch-pin 'valid-seen (+ 2 k) outs) 1)
                  (equal (fq468-metadata-latch-pin 'data-seen (+ 2 k) outs) data))))
  :hints (("Goal"
           :use (fq468-metadata-delivery-phase-indices
                 (:instance fq468-g50-buffered-metadata-stays-valid-and-stable-until-retirement
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-metadata-stall-clock
                            fq468-metadata-latch-clock fq468-metadata-latch-pin
                            fq468-auth-metadata-retention-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-the-same-valid-latch-survives-the-metadata-stall-window
  (let* ((outs (fq468-outputs envs initst)) (end (fq468-after-clocks n k))
         (data (fq468-metadata-latch-pin 'data-seen k outs)))
    (implies (and (natp k) (fq468-metadata-stall-window n k envs outs)
                  (equal (fq468-metadata-latch-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 192 data))
             (and (equal (fq468-metadata-latch-pin 'valid-seen end outs) 1)
                  (equal (fq468-metadata-latch-pin 'data-seen end outs) data))))
  :hints (("Goal" :induct (fq468-metadata-stall-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-metadata-stall-window fq468-after-clocks)
                           (fq468-outputs fq468-metadata-latch-pin fq468-metadata-stall-clock
                            unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-one-stall-retains-the-loaded-metadata-latch))
  :rule-classes nil))

(local (defthm fq468-a-taken-metadata-response-forwards-the-valid-latch
  (let* ((outs (fq468-outputs envs initst))
         (data (fq468-metadata-latch-pin 'data-seen k outs)))
    (implies (and (fq468-metadata-service-takes-result k envs outs)
                  (equal (fq468-metadata-latch-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 192 data))
             (and (equal (fq468-metadata-route-pin 'transfer k outs) 1)
                  (equal (fq468-metadata-route-pin 'response-data k outs)
                         (fq468-auth-expand-metadata 8 data)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-metadata-owner-routes-the-expanded-rom-record (base-cycle k))
                 (:instance fq468-metadata-route-has-no-override-at-its-single-sample
                    (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-metadata-service-takes-result
                            fq468-metadata-route-pin fq468-metadata-latch-pin
                            fq468-auth-metadata-edge-fsm-output-map fq468-auth-metadata-retention-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            fq468-auth-expand-metadata logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-the-loaded-embedding-header-survives-stalls-to-its-service-transfer
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-auth-rom-pin 'head-seen k outs))
         (first (+ 2 k))
         (take-cycle (fq468-after-clocks n first)))
    (implies (and (natp k) (fq468-auth-rom-request k envs outs)
                  (fq468-metadata-latch-clock k envs outs)
                  (fq468-metadata-stall-window n first envs outs)
                  (fq468-metadata-service-takes-result take-cycle envs outs))
             (and (equal (fq468-metadata-route-pin 'transfer take-cycle outs) 1)
                  (equal (fq468-metadata-route-pin 'response-data take-cycle outs)
                         (nth (- head 213744) *fq468-pinned-embedding-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-g50-admitted-embedding-header-loads-the-pinned-model-word
                 fq468-admitted-embedding-word-starts-a-live-metadata-latch
                 (:instance fq468-the-same-valid-latch-survives-the-metadata-stall-window (k (+ 2 k)))
                 (:instance fq468-a-taken-metadata-response-forwards-the-valid-latch
                   (k (fq468-after-clocks n (+ 2 k)))))
           :in-theory (disable fq468-outputs fq468-auth-rom-request fq468-auth-rom-pin fq468-metadata-latch-clock
                               fq468-metadata-latch-pin fq468-metadata-route-pin fq468-metadata-stall-window
                               fq468-metadata-service-takes-result fq468-after-clocks unsigned-byte-p
                               fq468-auth-expand-metadata nth)
           :do-not-induct t))
  :rule-classes nil)
