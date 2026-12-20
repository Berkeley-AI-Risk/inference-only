(in-package "SV")

(include-book "service-uart-exits" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; A waiting bridge after this clock either inherited a pending request
; or accepted a new STEP. In the latter case the physical log records
; this very clock as the opening. A stall preserves the prior index.
(local
 (defthm fq684-uart-origin-bound-advance
   (let* ((outs (fq468-outputs envs initst))
          (k (fq684-time reset n))
          (i (nth 0 (fq684-transcript reset n outs)))
          (next (nth 0 (fq684-transcript reset (+ 1 n) outs))))
     (implies (and (fq684-history reset n envs outs)
                   (< j n)
                   (implies (fq684-uart-pending-p k outs) (< j i))
                   (fq684-uart-pending-p (+ 2 k) outs))
              (< j next)))
   :hints (("Goal"
            :use ((:instance fq684-uart-step-wait-and-result-capture
                   (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                  (:instance fq684-uart-shell-observers-agree
                   (k (fq684-time reset n)) (outs (fq468-outputs envs initst)))
                  (:instance fq684-transcript-step (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq684-history fq684-uart-step-accepted-p
                             fq684-action fq684-observe nth)
                            ((tau-system) fq468-outputs fq684-transcript))
            :do-not-induct t))
   :rule-classes nil))

; Any earlier clock that left the bridge without an outstanding request
; strictly precedes the opening of the current one.
(defthm fq684-uart-pending-origin-after-idle
  (let* ((outs (fq468-outputs envs initst))
         (k (fq684-time reset n))
         (after (+ 2 (fq684-time reset j)))
         (i (nth 0 (fq684-transcript reset n outs))))
    (implies (and (fq684-history reset n envs outs)
                  (posp j) (< j n)
                  (not (fq684-uart-pending-p after outs))
                  (fq684-uart-pending-p k outs))
             (< j i)))
  :hints (("Goal"
           :induct (fq684-clock-induct n)
           :in-theory (e/d (fq684-history fq684-time)
                           ((tau-system) fq468-outputs fq684-transcript nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((equal j (1- n)))
           :use ((:instance fq684-shorter-history (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-origin-bound-advance (n (1- n))))
           :do-not-induct t))
  :rule-classes nil)

; Neither a completed reply nor an already pending CLEAR may be reused
; for a later successful response, including across arbitrary stalls.
(defthm fq684-g50-later-capture-requires-a-new-step
  (let* ((outs (fq468-outputs envs initst))
         (earlier (fq684-time reset j))
         (later (fq684-time reset n))
         (i (nth 0 (fq684-transcript reset n outs))))
    (implies (and (fq684-history reset n envs outs)
                  (fq684-uart-capture-p later outs)
                  (posp j) (< j n)
                  (or (fq684-uart-capture-p earlier outs)
                      (and (fq684-uart-pending-p earlier outs)
                           (equal (fq684-uart-pin 'clear-q earlier outs) 1))))
             (< j i)))
  :hints (("Goal"
           :use ((:instance fq684-history-prefix
                  (i j) (outs (fq468-outputs envs initst)))
                 (:instance fq684-g50-wait-release-and-cancel (n j))
                 fq684-g50-wait-release-and-cancel
                 fq684-uart-pending-origin-after-idle)
           :in-theory (disable (tau-system) fq468-outputs fq684-transcript nth)
           :do-not-induct t))
  :rule-classes nil)
