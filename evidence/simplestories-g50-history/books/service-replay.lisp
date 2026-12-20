(in-package "SV")

(include-book "service-ledger" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq684-time-zero
  (equal (fq684-time reset 0) (+ 2 reset))
  :hints (("Goal" :in-theory (enable fq684-time))))

(defthm fq684-time-next
  (equal (fq684-time reset (+ 1 n)) (+ 2 (fq684-time reset n)))
  :hints (("Goal" :in-theory (enable fq684-time))))

(defthm fq684-transcript-step
  (let* ((k (fq684-time reset n)) (tape (fq684-tape reset n outs)))
    (implies (natp n)
             (equal (fq684-transcript reset (+ 1 n) outs)
                    (fq684-observe n tape (fq684-action k outs) (fq684-address k outs)
                                   (fq684-data k outs) (fq684-transcript reset n outs)))))
  :hints (("Goal" :expand (fq684-transcript reset (+ 1 n) outs)))
  :rule-classes nil)

(local
 (defthm fq684-owner-induction-step
   (let ((k (fq684-time reset n)))
     (implies (and (natp n) (fq684-flow-at k outs) (fq684-active (+ 2 k) outs)
                   (implies (fq684-active k outs) (fq684-opened reset n rec outs)))
              (fq684-opened reset (+ 1 n)
                            (fq684-observe n (fq684-tape reset n outs)
                                           (fq684-action k outs) (fq684-address k outs)
                                           (fq684-data k outs) rec)
                            outs)))
   :hints (("Goal"
            :use ((:instance fq684-surviving-clock (k (fq684-time reset n))))
            :in-theory (e/d (fq684-opened fq684-observe fq684-action fq684-address nth)
                             ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-account-induction-step
   (let ((k (fq684-time reset n)))
     (implies (and (natp n)
                   (fq684-flow-at k outs) (fq684-cursor-at (+ 2 k) outs)
                   (fq684-tracked reset n k outs)
                   (implies (fq684-active (+ 2 k) outs)
                            (fq684-account-at k outs (fq684-tape reset n outs)
                                              (fq684-tape reset (+ 1 n) outs))))
              (fq684-tracked reset (+ 1 n) (+ 2 k) outs)))
   :hints (("Goal"
            :use (fq684-transcript-step
                  (:instance fq684-owner-induction-step (rec (fq684-transcript reset n outs)))
                  (:instance fq684-transcript-induction-step
                    (live (fq684-active (fq684-time reset n) outs))
                    (held (fq684-hold (fq684-time reset n) outs))
                    (frontier (fq684-progress (fq684-time reset n) outs))
                    (tape (fq684-tape reset n outs))
                    (action (fq684-action (fq684-time reset n) outs))
                    (address (fq684-address (fq684-time reset n) outs))
                    (data (fq684-data (fq684-time reset n) outs))
                    (next-held (fq684-hold (+ 2 (fq684-time reset n)) outs))
                    (next-frontier (fq684-progress (+ 2 (fq684-time reset n)) outs))
                    (next-tape (fq684-tape reset (+ 1 n) outs))
                    (rec (fq684-transcript reset n outs))))
            :in-theory (union-theories (theory 'minimal-theory)
                                        '(fq684-tracked fq684-account-at))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-g50-prefix-step
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs)
                  (fq684-tracked reset n k outs))
             (fq684-tracked reset (+ 1 n) (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq684-g50-surviving-event (k (fq684-time reset n)))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end (fq684-time reset n)) (slot 0))
                 (:instance fq684-g50-one-clock-tracks-the-replay-frontier
                            (k (fq684-time reset n)))
                 (:instance fq684-account-induction-step (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '((:e natp) fq684-tracked fq684-ram-clock-p fq684-ram-from-reset-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq684-clock-induct (n)
  (if (zp n) 0 (+ 1 (fq684-clock-induct (1- n)))))

(defthm fq684-qualified-shorter-prefix
  (let* ((k (fq684-time reset (1- n))))
    (implies (and (posp n) (fq684-ram-from-reset-p reset n (fq684-time reset n) envs outs))
             (and (fq684-ram-from-reset-p reset (1- n) k envs outs)
                  (fq684-ram-clock-p k envs outs))))
  :hints (("Goal"
           :use ((:instance fq684-ram-window-last (k (+ 2 reset))))
           :in-theory (e/d (fq684-ram-from-reset-p fq684-time)
                           ((tau-system) fq684-ram-window))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-time-before
   (implies (posp n)
            (equal (+ 2 (fq684-time reset (1- n))) (fq684-time reset n)))
   :hints (("Goal" :in-theory (enable fq684-time)))))

(defthm fq684-g50-transcript-through-every-prefix
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs))
             (fq684-tracked reset n k outs)))
  :hints (("Goal" :induct (fq684-clock-induct n)
           :in-theory (disable (tau-system) fq468-outputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq684-qualified-shorter-prefix (outs (fq468-outputs envs initst)))
                 (:instance fq684-g50-prefix-step (n (1- n))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use ((:instance fq684-g50-reset-starts-idle (k reset)))
           :in-theory (e/d (fq684-tracked fq684-active fq684-ram-from-reset-p (:e fq684-live))
                           ((tau-system) fq468-outputs fq684-transcript))
           :do-not-induct t))
  :rule-classes nil)

; There is a real earlier STEP. Its tape is the reset-rooted list then,
; its reads are observed synchronous outputs, and the extension is unique.
(defthm fq684-g50-every-held-token-has-the-exact-replayed-suffix
  (let* ((outs (fq468-outputs envs initst))
         (k (fq684-time reset n))
         (rec (fq684-transcript reset n outs))
         (source (nth 2 rec)) (lo (nth 1 rec))
         (writes (nth 5 rec)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (equal (fq676-pin 'phase-seen k outs) 22))
             (and (fq684-opened reset n rec outs)
                  (natp lo) (< lo (len source))
                  (equal (fq676-pin 'committed-seen k outs) (len source))
                  (equal (nth 3 rec) (fq684-slots lo (len source)))
                  (equal (nth 4 rec) (nthcdr lo source))
                  (equal writes (list (car writes)))
                  (equal (fq684-tape reset n outs) (append source writes)))))
  :hints (("Goal"
           :use (fq684-g50-transcript-through-every-prefix
                 (:instance fq684-transcript-at-publication
                    (rec (fq684-transcript reset n (fq468-outputs envs initst)))
                    (tape (fq684-tape reset n (fq468-outputs envs initst)))
                    (frontier (fq684-progress (fq684-time reset n) (fq468-outputs envs initst)))))
           :in-theory (e/d (fq684-tracked fq684-active fq684-hold fq684-progress
                            fq684-frontier (:e fq684-live))
                           ((tau-system) fq468-outputs fq684-transcript nth nthcdr
                            binary-append fq684-slots))
           :do-not-induct t))
  :rule-classes nil)
