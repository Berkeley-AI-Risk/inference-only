(in-package "SV")

(include-book "q-memory-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "operand-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "ssv-spec"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-outputs (envs initst)
  (fsm-eval envs initst (g50-candidate-board-fsm)))

(defund fq468-read-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-memory-edge-fsm-output-map))) (nth k outs)))

(defund fq468-tile-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-tile-edge-fsm-output-map))) (nth k outs)))

(defund fq468-clock (constraints k envs outs)
  (and (natp k)
       (>= (len envs) (+ k 3))
       (lhprobe-constraintlist-overridemux-eval constraints (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))

(in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs lhs-eval-zx
                   fq468-memory-edge-fsm-constraints fq468-tile-edge-fsm-constraints
                   acl2::ssv-rms-norm acl2::ssv-embedding
                   4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                   nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))

(local (defthm fq468-hold-one-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-clock (fq468-memory-edge-fsm-constraints) k envs outs)
                  (equal (fq468-read-pin 'read-seen k outs) 0)
                  (unsigned-byte-p 16 (fq468-read-pin 'latch-seen k outs)))
             (equal (fq468-read-pin 'latch-seen (+ 2 k) outs)
                    (fq468-read-pin 'latch-seen k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-disabled-activation-read-holds-the-operand
                                   (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (enable fq468-read-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-after-clocks (n k)
  (if (zp n) k (fq468-after-clocks (1- n) (+ 2 k))))

(defun fq468-no-activation-read (n k envs outs)
  (if (zp n)
      t
    (and (fq468-clock (fq468-memory-edge-fsm-constraints) k envs outs)
         (equal (fq468-read-pin 'read-seen k outs) 0)
         (unsigned-byte-p 16 (fq468-read-pin 'latch-seen k outs))
         (fq468-no-activation-read (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-read-latch-is-stable-through-a-finite-window-without-a-read
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-no-activation-read n k envs outs)
             (equal (fq468-read-pin 'latch-seen (fq468-after-clocks n k) outs)
                    (fq468-read-pin 'latch-seen k outs))))
  :hints (("Goal" :induct (fq468-no-activation-read n k envs (fq468-outputs envs initst))
           :in-theory (enable fq468-no-activation-read fq468-after-clocks)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-hold-one-clock :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-read-latch-observers-agree
  (and (equal (fq468-read-pin 'latch-seen k outs) (fq468-tile-pin 'operand-seen k outs))
       (equal (fq468-read-pin 'latch-seen k outs) (fq468-read-pin 'next-latch k outs)))
  :hints (("Goal" :in-theory (enable fq468-read-pin fq468-tile-pin)))))

(local (defthm fq468-4vec-reconstruct
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

; This mathematical premise is on the actual addressed RAM cell before the
; most recent read. The producer still needs the STEP ownership and RMS
; write history to establish that premise.
(defthm fq468-g50-tile-uses-the-model-coordinate-encoding-from-the-most-recent-read
  (let* ((outs (fq468-outputs envs initst))
         (take-phase (fq468-after-clocks stalls (+ 2 read-phase)))
         (memory (fq468-read-pin 'memory-seen read-phase outs))
         (norm (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image))
         (expected (loghead 16 (nth column (cdr norm)))))
    (implies
     (and (natp token) (< token 4019) (unsigned-byte-p 8 column)
          (fq468-clock (fq468-memory-edge-fsm-constraints) read-phase envs outs)
          (equal (fq468-read-pin 'read-seen read-phase outs) 1)
          (equal (fq468-read-pin 'address-seen read-phase outs) column)
          (unsigned-byte-p 10912 (4vec->upper memory))
          (unsigned-byte-p 10912 (4vec->lower memory))
          (equal (4vec-part-select (* 16 (- 681 column)) 16 memory) expected)
          (fq468-no-activation-read stalls (+ 2 read-phase) envs outs)
          (fq468-clock (fq468-tile-edge-fsm-constraints) take-phase envs outs)
          (equal (fq468-tile-pin 'valid-seen take-phase outs) 1)
          (equal (fq468-tile-pin 'ready-seen take-phase outs) 1))
     (and (equal (fq468-tile-pin 'accept take-phase outs) 1)
          (equal (fq468-tile-pin 'tile-input take-phase outs) expected)
          (equal (fq468-tile-pin 'retained (+ 2 take-phase) outs) expected))))
  :hints
  (("Goal" :use
    ((:instance fq468-g50-enabled-activation-read-loads-the-addressed-cell
       (base-cycle read-phase) (base-cycle+2 (+ 2 read-phase))
       (hi (4vec->upper (fq468-read-pin 'memory-seen read-phase (fq468-outputs envs initst))))
       (lo (4vec->lower (fq468-read-pin 'memory-seen read-phase (fq468-outputs envs initst)))))
     (:instance fq468-g50-read-latch-is-stable-through-a-finite-window-without-a-read
       (n stalls) (k (+ 2 read-phase)))
     fq468-g50-physical-tile-input-is-the-projection-read-latch
     (:instance fq468-g50-tile-accept-is-the-physical-weight-handshake
       (base-cycle (fq468-after-clocks stalls (+ 2 read-phase))))
     (:instance fq468-g50-accepted-weight-latches-the-read-operand-in-tile-0
       (base-cycle (fq468-after-clocks stalls (+ 2 read-phase)))
       (base-cycle+2 (+ 2 (fq468-after-clocks stalls (+ 2 read-phase))))))
    :in-theory (enable fq468-clock fq468-read-pin fq468-tile-pin fq468-outputs)
    :do-not-induct t))
  :rule-classes nil)
