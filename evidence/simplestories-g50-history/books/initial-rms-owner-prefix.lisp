(in-package "SV")

(include-book "initial-rms-owner-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-initial-rms-pin (key k outs)
  (fq468-frame-buffer-pin (fq565-initial-rms-ports-fsm-output-map) key k outs))

(defund fq565-initial-rms-healthy-clock (k envs outs)
  (let ((rise (+ 1 k))
        (next (+ 2 k)))
    (and (fq468-clock (fq565-initial-rms-ports-fsm-constraints) k envs outs)
         (equal (fq565-initial-rms-pin 'reset-low-seen k outs) 1)
         (equal (fq565-initial-rms-pin 'reset-rise-seen rise outs) 1)
         (equal (fq565-initial-rms-pin 'reset-after-seen next outs) 1)
         (equal (fq565-initial-rms-pin 'lock-low-seen k outs) 1)
         (equal (fq565-initial-rms-pin 'lock-rise-seen rise outs) 1)
         (equal (fq565-initial-rms-pin 'child-low-seen k outs) 0)
         (equal (fq565-initial-rms-pin 'child-rise-seen rise outs) 0)
         (equal (fq565-initial-rms-pin 'upstream-low-seen k outs) 0)
         (equal (fq565-initial-rms-pin 'upstream-rise-seen rise outs) 0))))

(defund fq565-initial-rms-live-clock (k envs outs)
  (and (fq565-initial-rms-healthy-clock k envs outs)
       (equal (fq565-initial-rms-pin 'clear-low-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'clear-rise-seen (+ 1 k) outs) 0)))

(defund fq565-initial-rms-empty-owner (k outs)
  (and (equal (fq565-initial-rms-pin 'engine-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'fault-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'expected-stage-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'expected-layer-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'owner-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'owned-position-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'done-seen k outs) 0)))

(defund fq565-first-rms-datapath-owner (position code k outs)
  (and (equal (fq565-initial-rms-pin 'engine-seen k outs) 1)
       (equal (fq565-initial-rms-pin 'fault-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'owner-seen k outs) 1)
       (equal (fq565-initial-rms-pin 'owned-position-seen k outs) position)
       (equal (fq565-initial-rms-pin 'hidden-exponent-seen k outs) code)
       (equal (fq565-initial-rms-pin 'current-stage-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'current-layer-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'current-position-seen k outs) position)
       (equal (fq565-initial-rms-pin 'done-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'started-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'row-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'input-done-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'pending-seen k outs) 0)))

(defund fq565-initial-rms-clear-clock (k envs outs)
  (and (fq565-initial-rms-healthy-clock k envs outs)
       (equal (fq565-initial-rms-pin 'fault-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'clear-low-seen k outs) 1)
       (unsigned-byte-p 1 (fq565-initial-rms-pin 'clear-rise-seen (+ 1 k) outs))))

(defund fq565-initial-rms-quiet-clock (k envs outs)
  (and (fq565-initial-rms-live-clock k envs outs)
       (equal (fq565-initial-rms-pin 'issue-seen k outs) 0)
       (equal (fq565-initial-rms-pin 'head-seen k outs) 0)))

(local
 (deftheory fq565-initial-rms-open-observers
   '(fq565-initial-rms-pin fq468-frame-buffer-pin fq468-clock fq468-outputs
     (:e fq565-initial-rms-ports-fsm-output-map))))

(local
 (deftheory fq565-initial-rms-keep-fsm-closed
   '((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
     nth nthcdr take unsigned-byte-p
     lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
     (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence))))

(defthm fq565-g50-clear-clock-establishes-the-empty-initial-rms-owner
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq565-initial-rms-clear-clock k envs outs)
             (fq565-initial-rms-empty-owner (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq565-g50-sampled-clear-empties-the-initial-rms-owner
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (set-difference-theories
                        (union-theories (theory 'fq565-initial-rms-open-observers)
                          (enable fq565-initial-rms-clear-clock fq565-initial-rms-healthy-clock
                                  fq565-initial-rms-empty-owner))
                        (theory 'fq565-initial-rms-keep-fsm-closed))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-initial-rms-empty-owner-survives-a-quiet-clock
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq565-initial-rms-empty-owner k outs)
                   (fq565-initial-rms-quiet-clock k envs outs))
              (fq565-initial-rms-empty-owner (+ 2 k) outs)))
   :hints (("Goal"
            :use ((:instance fq565-g50-no-stage-or-head-offer-holds-the-empty-initial-rms-owner
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (set-difference-theories
                         (union-theories (theory 'fq565-initial-rms-open-observers)
                           (enable fq565-initial-rms-quiet-clock fq565-initial-rms-live-clock
                                   fq565-initial-rms-healthy-clock fq565-initial-rms-empty-owner))
                         (theory 'fq565-initial-rms-keep-fsm-closed))
            :do-not-induct t))
   :rule-classes nil))

(defun fq565-initial-rms-quiet-prefix (n k envs outs)
  (if (zp n)
      t
    (and (fq565-initial-rms-quiet-clock k envs outs)
         (fq565-initial-rms-quiet-prefix (1- n) (+ 2 k) envs outs))))

(defthm fq565-g50-empty-initial-rms-owner-persists-until-the-first-offer
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq565-initial-rms-empty-owner k outs)
                  (fq565-initial-rms-quiet-prefix n k envs outs))
             (fq565-initial-rms-empty-owner (+ k (* 2 n)) outs)))
  :hints (("Goal"
           :induct (fq565-initial-rms-quiet-prefix n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-initial-rms-empty-owner
                               fq565-initial-rms-quiet-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq565-initial-rms-empty-owner-survives-a-quiet-clock))
  :rule-classes nil)

(defthm fq565-g50-first-rms-offer-claims-the-empty-datapath-at-the-replay-position
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (fq565-initial-rms-empty-owner k outs)
                  (fq565-initial-rms-live-clock k envs outs)
                  (equal (fq565-initial-rms-pin 'head-seen k outs) 0)
                  (equal (fq565-initial-rms-pin 'issue-seen k outs) 1)
                  (equal (fq565-initial-rms-pin 'stage-seen k outs) 0)
                  (equal (fq565-initial-rms-pin 'layer-seen k outs) 0)
                  (equal (fq565-initial-rms-pin 'position-seen k outs) position)
                  (equal (fq565-initial-rms-pin 'exponent-seen k outs) code))
             (and (equal (fq565-initial-rms-pin 'ready k outs) 1)
                  (equal (fq565-initial-rms-pin 'accepted k outs) 1)
                  (fq565-first-rms-datapath-owner position code (+ 2 k) outs))))
  :hints (("Goal"
           :use ((:instance fq565-g50-initial-rms-acceptance-latches-the-first-position-and-exponent
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (set-difference-theories
                        (union-theories (theory 'fq565-initial-rms-open-observers)
                          (enable fq565-initial-rms-empty-owner fq565-initial-rms-live-clock
                                  fq565-initial-rms-healthy-clock fq565-first-rms-datapath-owner))
                        (theory 'fq565-initial-rms-keep-fsm-closed))
           :do-not-induct t))
  :rule-classes nil)
