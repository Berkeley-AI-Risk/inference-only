(in-package "SV")

(include-book "service-uart-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; At each prefix use only RX, the clock, and the shell interface. Neither
; receiver bytes, bridge mode, eligibility nor TX readiness is an input.
(defun fq684-uart-services (n k outs)
  (if (zp n) nil
    (cons (fq684-uart-service-at k outs)
          (fq684-uart-services (1- n) (+ 2 k) outs))))

(defun fq684-uart-run (samples services u)
  (if (endp samples) u
    (fq684-uart-run (cdr samples) (cdr services)
                    (fq684-uart-next (car samples)
                                     (fq684-uart-model-service (car services) u) u))))

(defun fq684-uart-trace (samples services u)
  (if (endp samples) nil
    (let ((service (fq684-uart-model-service (car services) u)))
      (cons (fq684-uart-observation service u)
            (fq684-uart-trace (cdr samples) (cdr services)
                              (fq684-uart-next (car samples) service u))))))

(defun fq684-uart-observed-trace (n k outs)
  (if (zp n) nil
    (cons (fq684-uart-observed-at k outs)
          (fq684-uart-observed-trace (1- n) (+ 2 k) outs))))

(defthm fq684-uart-arbitrary-window
  (let* ((outs (fq468-outputs envs initst))
         (u (fq684-uart-at k outs))
         (after (fq684-uart-at (+ k (* 2 n)) outs))
         (samples (fq468-uart-rx-input-window n k envs))
         (services (fq684-uart-services n k outs)))
    (implies (and (natp k) (natp n) (fq684-uart-state-p u)
                  (fq684-uart-window n k envs outs))
             (and (fq684-uart-state-p after)
                  (equal after (fq684-uart-run samples services u))
                  (equal (fq684-uart-observed-trace n k outs)
                         (fq684-uart-trace samples services u)))))
  :hints (("Goal"
           :induct (fq684-uart-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-uart-rx-input-window)
                            ((tau-system) fq468-outputs fq684-uart-at fq684-uart-state-p
                             fq684-uart-clock-p fq684-uart-observed-at fq684-uart-next
                             fq684-uart-model-service fq684-uart-service-at fq468-uart-rx-pad-input))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq684-uart-live-step :do-not-induct t))
  :rule-classes nil)

(defund fq684-uart-from-pins (reset n envs outs)
  (fq684-uart-run (fq468-uart-rx-input-window n (+ 2 reset) envs)
                  (fq684-uart-services n (+ 2 reset) outs) *fq684-uart-initial*))

(defund fq684-uart-decision (reset n k envs outs)
  (let ((u (fq684-uart-from-pins reset n envs outs)))
    (fq684-uart-observation (fq684-uart-model-service (fq684-uart-service-at k outs) u) u)))

(defthm fq684-uart-inputs-determine-every-command-and-serialized-bit
  (let* ((outs (fq468-outputs envs initst))
         (u (fq684-uart-at k outs)))
    (implies (fq684-uart-history-p reset n k envs outs)
             (and (fq684-uart-state-p u)
                  (equal u (fq684-uart-from-pins reset n envs outs))
                  (equal (fq684-uart-observed-at k outs) (fq684-uart-decision reset n k envs outs))
                  (equal (fq684-uart-observed-trace n (+ 2 reset) outs)
                         (fq684-uart-trace (fq468-uart-rx-input-window n (+ 2 reset) envs)
                                           (fq684-uart-services n (+ 2 reset) outs)
                                           *fq684-uart-initial*)))))
  :hints (("Goal"
           :use ((:instance fq684-uart-reset-state (k reset))
                 (:instance fq684-uart-arbitrary-window (k (+ 2 reset)))
                 fq684-uart-live-step)
           :in-theory (e/d (fq684-uart-history-p fq684-uart-from-pins fq684-uart-decision)
                           ((tau-system) fq468-outputs fq684-uart-window fq684-uart-run
                            fq684-uart-trace fq684-uart-services fq684-uart-observed-trace
                            fq468-uart-rx-input-window))
           :do-not-induct t))
  :rule-classes nil)
