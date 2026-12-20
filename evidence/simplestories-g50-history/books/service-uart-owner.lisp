(in-package "SV")

(include-book "service-uart-reply" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-winner-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "first-tape-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq684-uart-owner-aliases
  (and (equal (fq684-uart-pin 'append-take k outs) (fq468-tape-pin 'append-seen k outs))
       (equal (fq684-uart-pin 'append-token k outs) (fq468-tape-pin 'token-seen k outs))
       (equal (fq684-uart-pin 'shell-state-seen k outs) (fq676-pin 'phase-seen k outs))
       (equal (fq684-uart-pin 'generated-seen k outs) (fq684-win-pin 'generated k outs)))
  :hints (("Goal" :in-theory
           (e/d (fq684-uart-pin fq468-tape-pin fq676-pin fq684-win-pin
                 (:e fq684-uart-ports-fsm-output-map) (:e fq468-first-tape-edge-fsm-output-map)
                 (:e fq676-step-ports-fsm-output-map) (:e fq684-win-ports-fsm-output-map))
                (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil)

; Service-side observations at any ordinal are functions of the preceding
; RX samples, the measured machine contacts and the initial reset.
(defthm fq684-uart-command-from-inputs
  (let* ((outs (fq468-outputs envs initst))
         (decision (fq684-uart-decision reset n k envs outs)))
    (implies (fq684-uart-history-p reset n k envs outs)
             (and (equal (fq468-tape-pin 'append-seen k outs) (nth 0 decision))
                  (equal (fq676-pin 'step-take k outs) (nth 1 decision))
                  (equal (fq676-pin 'token-take-seen k outs) (nth 2 decision))
                  (equal (fq676-pin 'clear-low-seen k outs) (nth 3 decision))
                  (equal (fq468-tape-pin 'token-seen k outs) (nth 4 decision))
                  (equal (fq676-pin 'append-valid-seen k outs) (nth 5 decision))
                  (equal (fq676-pin 'step-valid-seen k outs) (nth 6 decision))
                  (equal (fq684-uart-pin 'pad k outs) (nth 7 decision))
                  (iff (fq684-uart-capture-p k outs) (equal (nth 8 decision) 1)))))
  :hints (("Goal"
           :use (fq684-uart-inputs-determine-every-command-and-serialized-bit
                 (:instance fq684-uart-shell-observers-agree (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-owner-aliases (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq684-uart-observed-at fq684-uart-capture-p nth)
                           ((tau-system) fq468-outputs fq684-uart-services fq684-uart-observed-trace
                            fq468-uart-rx-input-window fq684-uart-trace))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-uart-observation-ownership
   (let* ((u (fq684-uart-at k outs))
          (service (fq684-uart-model-service (fq684-uart-service-at k outs) u))
          (decision (fq684-uart-observation service u)))
     (and (implies (equal (nth 2 decision) 1)
                   (equal (fq684-uart-pin 'shell-state-seen k outs) 22))
          (implies (equal (nth 1 decision) 1)
                   (and (not (fq684-uart-pending-p k outs)) (equal (nth 2 decision) 0)))
          (implies (and (fq684-uart-pending-p k outs)
                        (equal (fq684-uart-pin 'active-seen k outs) 1)
                        (equal (fq684-uart-pin 'failed-seen k outs) 0)
                        (equal (fq684-uart-pin 'locked-seen k outs) 1)
                        (equal (fq684-uart-pin 'shell-fail-seen k outs) 0)
                        (equal (fq684-uart-pin 'child-seen k outs) 0)
                        (equal (fq684-uart-pin 'clear-q k outs) 0)
                        (equal (fq684-uart-pin 'shell-state-seen k outs) 22))
                   (equal (nth 8 decision) 1))))
   :hints (("Goal" :in-theory (e/d (fq684-uart-at fq684-uart-model-service
                                    fq684-uart-service-at fq684-uart-observation
                                    fq684-uart-service fq684-uart-pending-p nth)
                                   ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-uart-capture-and-step-ownership
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq684-uart-history-p reset n k envs outs)
             (and (implies (fq684-uart-capture-p k outs)
                           (and (equal (fq676-pin 'phase-seen k outs) 22)
                                (equal (fq676-pin 'token-take-seen k outs) 1)
                                (fq684-uart-pending-p k outs)))
                  (implies (equal (fq676-pin 'step-take k outs) 1)
                           (and (not (fq684-uart-pending-p k outs))
                                (equal (fq676-pin 'token-take-seen k outs) 0)))
                  (implies (and (fq684-uart-pending-p k outs)
                                (equal (fq684-uart-pin 'active-seen k outs) 1)
                                (equal (fq684-uart-pin 'failed-seen k outs) 0)
                                (equal (fq684-uart-pin 'locked-seen k outs) 1)
                                (equal (fq684-uart-pin 'shell-fail-seen k outs) 0)
                                (equal (fq684-uart-pin 'child-seen k outs) 0)
                                (equal (fq684-uart-pin 'clear-q k outs) 0)
                                (equal (fq676-pin 'phase-seen k outs) 22))
                           (fq684-uart-capture-p k outs)))))
  :hints (("Goal"
           :use (fq684-uart-inputs-determine-every-command-and-serialized-bit
                 fq684-uart-command-from-inputs
                 fq684-uart-step-wait-and-result-capture
                 (:instance fq684-uart-observation-ownership (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-owner-aliases (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-shell-observers-agree (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq684-uart-decision))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-uart-reset-has-no-owner
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq684-uart-history-p reset 0 k envs outs)
             (not (fq684-uart-pending-p k outs))))
  :hints (("Goal"
           :use ((:instance fq684-uart-reset-state (k reset)))
           :in-theory (e/d (fq684-uart-history-p fq684-uart-at fq684-uart-pending-p)
                           ((tau-system) fq468-outputs fq684-uart-window))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-uart-window-first
   (implies (and (posp m) (fq684-uart-window m k envs outs))
            (fq684-uart-clock-p k envs outs))
   :hints (("Goal" :expand (fq684-uart-window m k envs outs)
            :in-theory (disable (tau-system) fq684-uart-window)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-uart-history-prefix
  (implies (and (fq684-uart-history-p reset n k envs outs)
                (natp i) (<= i n))
           (fq684-uart-history-p reset i (+ 2 reset (* 2 i)) envs outs))
  :hints (("Goal"
           :cases ((equal i n))
           :use ((:instance fq684-uart-split-window
                  (n i) (m (- n i)) (k (+ 2 reset)))
                 (:instance fq684-uart-window-first (m (- n i)) (k (+ 2 reset (* 2 i)))))
           :in-theory (e/d (fq684-uart-history-p)
                           ((tau-system) fq684-uart-window))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-uart-history-previous
  (implies (and (natp n) (natp k)
                (fq684-uart-history-p reset (+ 1 n) (+ 2 k) envs outs))
           (fq684-uart-history-p reset n k envs outs))
  :hints (("Goal"
           :use ((:instance fq684-uart-history-prefix
                  (n (+ 1 n)) (k (+ 2 k)) (i n)))
           :in-theory (e/d (fq684-uart-history-p)
                           ((tau-system) fq684-uart-window))
           :do-not-induct t))
  :rule-classes nil)
