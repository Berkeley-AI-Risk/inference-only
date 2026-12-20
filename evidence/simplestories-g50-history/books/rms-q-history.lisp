(in-package "SV")

(include-book "rms-q-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs lhs-eval-zx
                   fq468-rms-zero-edge-fsm-constraints fq468-rms-route-edge-fsm-constraints
                   4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                   nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))

(defund fq468-rms-zero-read (k envs outs)
  (let ((memory (fq468-rms-pin 'memory-seen k outs)))
    (and (fq468-clock (fq468-rms-zero-edge-fsm-constraints) k envs outs)
         (equal (fq468-rms-pin 'read-seen k outs) 1)
         (equal (fq468-rms-pin 'read-address-seen k outs) 0)
         (unsigned-byte-p 4096 (4vec->upper memory))
         (unsigned-byte-p 4096 (4vec->lower memory)))))

(defund fq468-rms-hold-edge (k envs outs)
  (and (fq468-clock (fq468-rms-zero-edge-fsm-constraints) k envs outs)
       (equal (fq468-rms-pin 'read-seen k outs) 0)
       (unsigned-byte-p 16 (fq468-rms-pin 'latch-seen k outs))))

(defun fq468-no-rms-read (n k envs outs)
  (if (zp n)
      t
    (and (fq468-rms-hold-edge k envs outs)
         (fq468-no-rms-read (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-rms-reconstruct-memory
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local (defthm fq468-rms-read-at-zero
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-rms-zero-read k envs outs) (integerp (fq468-rms-zero k outs)))
             (equal (fq468-rms-pin 'latch-seen (+ 2 k) outs)
                    (fq468-rms-zero k outs))))
  :hints (("Goal" :use
           ((:instance fq468-g50-rms-read-zero-captures-the-cell
              (base-cycle k) (base-cycle+2 (+ 2 k))
              (hi (4vec->upper (fq468-rms-pin 'memory-seen k (fq468-outputs envs initst))))
              (lo (4vec->lower (fq468-rms-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (enable fq468-rms-zero-read fq468-rms-zero fq468-rms-pin
                              fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-rms-latch-hold-one
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-rms-hold-edge k envs outs)
             (equal (fq468-rms-pin 'latch-seen (+ 2 k) outs)
                    (fq468-rms-pin 'latch-seen k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-rms-disabled-read-holds
                            (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (enable fq468-rms-hold-edge fq468-rms-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-rms-latch-holds-through-reads-disabled
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-no-rms-read n k envs outs)
             (equal (fq468-rms-pin 'latch-seen (fq468-after-clocks n k) outs)
                    (fq468-rms-pin 'latch-seen k outs))))
  :hints (("Goal" :induct (fq468-no-rms-read n k envs (fq468-outputs envs initst))
           :in-theory (enable fq468-no-rms-read fq468-after-clocks)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-rms-latch-hold-one :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-last-rms-store-zero-supplies-the-latched-word
  (let* ((outs (fq468-outputs envs initst))
         (read-phase (fq468-after-clocks gap (+ 2 store-phase)))
         (load-phase (fq468-after-clocks stalls (+ 2 read-phase))))
    (implies (and (fq468-rms-zero-write store-phase envs outs)
                  (fq468-rms-zero-no-overwrite gap (+ 2 store-phase) envs outs)
                  (fq468-rms-zero-read read-phase envs outs)
                  (fq468-no-rms-read stalls (+ 2 read-phase) envs outs))
             (equal (fq468-rms-pin 'latch-seen load-phase outs)
                    (fq468-rms-pin 'write-data-seen store-phase outs))))
  :hints (("Goal" :use
           ((:instance fq468-rms-zero-after-write (k store-phase))
            (:instance fq468-g50-rms-zero-keeps-its-value-until-overwritten
              (n gap) (k (+ 2 store-phase)))
            (:instance fq468-rms-read-at-zero (k (fq468-after-clocks gap (+ 2 store-phase))))
            (:instance fq468-g50-rms-latch-holds-through-reads-disabled
              (n stalls) (k (+ 2 (fq468-after-clocks gap (+ 2 store-phase))))))
           :in-theory (enable fq468-rms-zero-write)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-rms-source-observers-agree
  (and (equal (fq468-rms-route-pin 'store k outs) (fq468-rms-pin 'write-seen k outs))
       (equal (fq468-rms-route-pin 'rms-word k outs) (fq468-rms-pin 'write-data-seen k outs))
       (equal (fq468-rms-route-pin 'scratch-word-seen k outs)
              (fq468-rms-pin 'latch-seen k outs))
       (equal (fq468-rms-route-pin 'q-input k outs) (fq468-store-pin 'write-data-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-rms-route-pin fq468-rms-pin fq468-store-pin)))
  :rule-classes nil))

(defund fq468-rms-result-zero-controls (k envs outs)
  (and (fq468-clock (fq468-rms-route-edge-fsm-constraints) k envs outs)
       (fq468-clock (fq468-rms-zero-edge-fsm-constraints) k envs outs)
       (equal (fq468-rms-route-pin 'engine-seen k outs) 1)
       (equal (fq468-rms-route-pin 'fault-seen k outs) 0)
       (equal (fq468-rms-route-pin 'clear-seen k outs) 0)
       (equal (fq468-rms-route-pin 'locked-seen k outs) 1)
       (equal (fq468-rms-route-pin 'upstream-seen k outs) 0)
       (equal (fq468-rms-route-pin 'child-seen k outs) 0)
       (equal (fq468-rms-route-pin 'result-valid-seen k outs) 1)
       (equal (fq468-rms-route-pin 'result-row-seen k outs) 0)
       (equal (fq468-rms-route-pin 'result-last-seen k outs) 0)
       (equal (fq468-rms-route-pin 'output-index-seen k outs) 0)
       (unsigned-byte-p 16 (fq468-rms-route-pin 'rms-word k outs))))

(defthm fq468-g50-rms-result-zero-supplies-its-scratch-store
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-rms-result-zero-controls k envs outs)
                  (equal (fq468-rms-pin 'write-address-seen k outs) 0))
             (and (equal (fq468-rms-route-pin 'rms-ready k outs) 1)
                  (fq468-rms-zero-write k envs outs)
                  (equal (fq468-rms-pin 'write-data-seen k outs)
                         (fq468-rms-route-pin 'rms-word k outs)))))
  :hints (("Goal" :use ((:instance fq468-g50-ordered-rms-result-zero-enables-its-scratch-write
                             (base-cycle k))
                        (:instance fq468-rms-source-observers-agree
                             (outs (fq468-outputs envs initst))))
           :in-theory (enable fq468-rms-result-zero-controls fq468-rms-zero-write
                              fq468-rms-route-pin fq468-rms-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-rms-q-select (k envs outs)
  (and (fq468-clock (fq468-rms-route-edge-fsm-constraints) k envs outs)
       (equal (fq468-rms-route-pin 'engine-seen k outs) 2)
       (equal (fq468-rms-route-pin 'stage-seen k outs) 1)
       (equal (fq468-rms-route-pin 'fault-seen k outs) 0)
       (equal (fq468-rms-route-pin 'clear-seen k outs) 0)))

(local (defthm fq468-rms-q-route
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-rms-q-select k envs outs)
                  (unsigned-byte-p 16 (fq468-rms-pin 'latch-seen k outs)))
             (equal (fq468-store-pin 'write-data-seen k outs)
                    (fq468-rms-pin 'latch-seen k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-q-mux-selects-the-physical-rms-latch
                             (base-cycle k))
                        (:instance fq468-rms-source-observers-agree
                             (outs (fq468-outputs envs initst))))
           :in-theory (enable fq468-rms-q-select fq468-rms-route-pin fq468-rms-pin
                              fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-accepted-rms-result-zero-supplies-the-q-write-word
  (let* ((outs (fq468-outputs envs initst))
         (read-phase (fq468-after-clocks gap (+ 2 result-phase)))
         (load-phase (fq468-after-clocks stalls (+ 2 read-phase))))
    (implies (and (fq468-rms-result-zero-controls result-phase envs outs)
                  (equal (fq468-rms-pin 'write-address-seen result-phase outs) 0)
                  (fq468-rms-zero-no-overwrite gap (+ 2 result-phase) envs outs)
                  (fq468-rms-zero-read read-phase envs outs)
                  (fq468-no-rms-read stalls (+ 2 read-phase) envs outs)
                  (fq468-rms-q-select load-phase envs outs))
             (equal (fq468-store-pin 'write-data-seen load-phase outs)
                    (fq468-rms-route-pin 'rms-word result-phase outs))))
  :hints (("Goal" :use
           ((:instance fq468-g50-rms-result-zero-supplies-its-scratch-store (k result-phase))
            (:instance fq468-g50-last-rms-store-zero-supplies-the-latched-word
              (store-phase result-phase))
            (:instance fq468-rms-q-route
              (k (fq468-after-clocks stalls (+ 2 (fq468-after-clocks gap (+ 2 result-phase)))))))
           :in-theory (enable fq468-rms-result-zero-controls)
           :do-not-induct t))
  :rule-classes nil)

; The numerical premise is now on the accepted RMS result. The data at
; both memories, both read latches and the receiving tile is derived.
(defthm fq468-g50-model-rms-result-zero-supplies-tile-0
  (let* ((outs (fq468-outputs envs initst))
         (scratch-read (fq468-after-clocks scratch-gap (+ 2 result-phase)))
         (q-write (fq468-after-clocks scratch-stalls (+ 2 scratch-read)))
         (q-read (fq468-after-clocks q-gap (+ 2 q-write)))
         (take-phase (fq468-after-clocks q-stalls (+ 2 q-read)))
         (q-memory (fq468-read-pin 'memory-seen q-read outs))
         (norm (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image))
         (expected (loghead 16 (nth 0 (cdr norm)))))
    (implies
     (and (natp token) (< token 4019)
          (fq468-rms-result-zero-controls result-phase envs outs)
          (equal (fq468-rms-pin 'write-address-seen result-phase outs) 0)
          (equal (fq468-rms-route-pin 'rms-word result-phase outs) expected)
          (fq468-rms-zero-no-overwrite scratch-gap (+ 2 result-phase) envs outs)
          (fq468-rms-zero-read scratch-read envs outs)
          (fq468-no-rms-read scratch-stalls (+ 2 scratch-read) envs outs)
          (fq468-rms-q-select q-write envs outs)
          (fq468-column-zero-write q-write envs outs)
          (fq468-column-zero-no-overwrite q-gap (+ 2 q-write) envs outs)
          (fq468-clock (fq468-memory-edge-fsm-constraints) q-read envs outs)
          (equal (fq468-read-pin 'read-seen q-read outs) 1)
          (equal (fq468-read-pin 'address-seen q-read outs) 0)
          (unsigned-byte-p 10912 (4vec->upper q-memory))
          (unsigned-byte-p 10912 (4vec->lower q-memory))
          (fq468-no-activation-read q-stalls (+ 2 q-read) envs outs)
          (fq468-clock (fq468-tile-edge-fsm-constraints) take-phase envs outs)
          (equal (fq468-tile-pin 'valid-seen take-phase outs) 1)
          (equal (fq468-tile-pin 'ready-seen take-phase outs) 1))
     (and (equal (fq468-tile-pin 'accept take-phase outs) 1)
          (equal (fq468-tile-pin 'tile-input take-phase outs) expected)
          (equal (fq468-tile-pin 'retained (+ 2 take-phase) outs) expected))))
  :hints (("Goal" :use
           ((:instance fq468-g50-accepted-rms-result-zero-supplies-the-q-write-word
              (gap scratch-gap) (stalls scratch-stalls))
            (:instance fq468-g50-last-column-zero-store-of-model-data-supplies-tile-0
              (write-phase (fq468-after-clocks scratch-stalls
                              (+ 2 (fq468-after-clocks scratch-gap (+ 2 result-phase)))))
              (gap q-gap) (stalls q-stalls)))
           :do-not-induct t))
  :rule-classes nil)
