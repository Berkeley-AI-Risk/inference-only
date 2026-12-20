(in-package "SV")

(include-book "final-rms-divider-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-final-divider-holds (rootp k envs outs)
  (let ((phase (fqdf-p 'phase-seen k outs)))
    (and (fq468-clock (fqde-edge-fsm-constraints) k envs outs)
         (unsigned-byte-p 5 phase)
         (if rootp
             (and (equal (fqdf-p 'rms-reset-seen k outs) 1)
                  (equal (fqdf-p 'rise-reset-seen (+ 1 k) outs) 1)
                  (equal (fqdf-p 'after-reset-seen (+ 2 k) outs) 1)
                  (equal (fqdf-p 'clear-seen k outs) 0)
                  (equal (fqdf-p 'rise-clear-seen (+ 1 k) outs) 0)
                  (equal (fqdf-p 'lock-seen k outs) 1)
                  (equal (fqdf-p 'rise-lock-seen (+ 1 k) outs) 1)
                  (equal (fqdf-p 'fault-seen k outs) 0)
                  (<= 7 phase) (<= phase 13))
           (not (equal phase 1))))))

(defun fq468-final-divider-hold-window (rootp n k envs outs)
  (if (zp n)
      t
    (and (fq468-final-divider-holds rootp k envs outs)
         (fq468-final-divider-hold-window rootp (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-final-divider-register-holds-for-one-clock
  (let ((outs (fq468-outputs envs initst))
        (key (if rootp 'den-seen 'memory-seen)))
    (implies (and (fq468-final-divider-holds rootp k envs outs)
                  (unsigned-byte-p (if rootp 23 4096) (fqdf-p key k outs)))
             (equal (fqdf-p key (+ 2 k) outs) (fqdf-p key k outs))))
  :hints (("Goal"
           :cases (rootp)
           :use ((:instance fqde-retain-root
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fqde-retain-memory (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (fqdf-theory fq468-final-divider-holds)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-final-retains-the-stored-root-or-input-vector-until-a-lane-read
  (let ((outs (fq468-outputs envs initst))
        (key (if rootp 'den-seen 'memory-seen)))
    (implies (and (natp n) (natp k)
                  (fq468-final-divider-hold-window rootp n k envs outs)
                  (unsigned-byte-p (if rootp 23 4096) (fqdf-p key k outs)))
             (equal (fqdf-p key (+ k (* 2 n)) outs) (fqdf-p key k outs))))
  :hints (("Goal" :induct (fq468-final-divider-hold-window rootp n k envs
                            (fq468-outputs envs initst))
           :in-theory (e/d (fq468-final-divider-hold-window)
                           (fq468-final-divider-holds fq468-outputs fqdf-p unsigned-byte-p fsm-eval)))
          ("Subgoal *1/2" :use fq468-final-divider-register-holds-for-one-clock
           :do-not-induct t :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defund fq468-final-divider-lane-read (k lane envs outs)
  (and (fqdf-health k envs outs)
       (unsigned-byte-p 8 lane)
       (equal (fqdf-p 'phase-seen k outs) 8)
       (equal (fqdf-p 'idx-seen k outs) lane)
       (equal (fqdf-p 'rv-seen k outs) 0)))

(defthm fq468-g50-final-reads-the-indexed-input-word-for-the-divider-request
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-final-divider-lane-read k lane envs outs)
                  (unsigned-byte-p 4096 mem)
                  (equal (fqdf-p 'memory-seen k outs) mem))
             (and (equal (fqdf-p 'phase-seen (+ 2 k) outs) 9)
                  (equal (fqdf-p 'idx-seen (+ 2 k) outs) lane)
                  (equal (fqdf-p 'word-seen (+ 2 k) outs) (fq468-final-rms-divider-word mem lane))
                  (equal (fqdf-p 'memory-seen (+ 2 k) outs) mem)
                  (equal (fqdf-p 'fault-seen (+ 2 k) outs) 0))))
  :hints (("Goal"
           :use ((:instance fqde-read-memory (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fqde-lane-read (base-cycle k) (base-cycle+1 (+ 1 k))
                   (base-cycle+2 (+ 2 k))))
           :in-theory (fqdf-theory fq468-final-divider-lane-read)
           :do-not-induct t))
  :rule-classes nil)
