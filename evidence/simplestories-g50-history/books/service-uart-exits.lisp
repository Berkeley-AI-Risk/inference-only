(in-package "SV")

(include-book "service-uart-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The native bridge has one outstanding request. The sampled clear
; register takes priority over a result. A fault can suppress a raw
; token transfer at the bridge without an immediate change of ownership.
(defthm fq684-g50-wait-release-and-cancel
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (pending (fq684-uart-pending-p k outs))
         (next-pending (fq684-uart-pending-p (+ 2 k) outs))
         (raw (fq676-pin 'token-take-seen k outs))
         (accept (fq684-uart-step-accepted-p k outs))
         (capture (fq684-uart-capture-p k outs))
         (clear (fq684-uart-pin 'clear-q k outs))
         (failed (fq684-uart-pin 'failed-seen k outs)))
    (implies (fq684-history reset n envs outs)
             (and (implies accept (and (not pending) next-pending (not capture)))
                  (implies pending
                           (and (not accept)
                                (iff next-pending (and (equal clear 0) (not capture)))))
                  (implies (and pending (equal clear 1))
                           (and (not capture) (not next-pending) (not (equal raw 1))))
                  (implies (equal failed 1) (and (not accept) (not capture)))
                  (implies capture (and pending (not next-pending))))))
  :hints (("Goal"
           :use ((:instance fq684-uart-capture-and-step-ownership
                    (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                 (:instance fq684-uart-step-wait-and-result-capture
                    (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                 (:instance fq684-uart-shell-observers-agree
                    (outs (fq468-outputs envs initst)) (k (fq684-time reset n))))
           :in-theory (e/d (fq684-history fq684-uart-step-accepted-p)
                           ((tau-system) fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)


; An active job has only three kinds of exits. CLEAR or reset drops
; the visible list. Otherwise the shell must fail or transfer the token.
; An already held token stays stable through an arbitrary wait.
(local
 (defthm fq684-shell-exits
   (let ((after (+ 2 k)))
     (implies (and (fq684-flow-at k outs) (fq676-transfer-result-p k outs))
              (and (implies (fq684-ram-erase-p k outs)
                            (and (not (fq684-active after outs))
                                 (equal (fq676-pin 'tape-seen after outs) 0)
                                 (equal (fq676-pin 'committed-seen after outs) 0)))
                   (implies (and (fq684-active k outs) (not (fq684-active after outs)))
                            (or (not (and (equal (fq676-pin 'reset-low-seen k outs) 1)
                                          (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                                          (equal (fq676-pin 'reset-after-seen after outs) 1)
                                          (equal (fq676-pin 'clear-low-seen k outs) 0)))
                                (and (equal (fq676-pin 'phase-seen after outs) 31)
                                     (equal (fq676-pin 'fail-seen after outs) 1))
                                (and (fq684-hold k outs)
                                     (equal (fq676-pin 'token-take-seen k outs) 1)
                                     (equal (fq676-pin 'phase-seen after outs) 0))))
                   (implies (and (fq684-hold k outs) (fq684-active after outs))
                            (and (fq684-hold after outs)
                                 (equal (fq676-pin 'token-take-seen k outs) 0))))))
   :hints (("Goal" :in-theory (e/d (fq684-ram-erase-p fq684-ram-erase
                                     fq684-flow-at fq684-flow fq684-active fq684-hold
                                     fq676-transfer-result-p fq676-step-effect)
                                    ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-keep
   (implies (fq684-ram-clock-p k envs outs)
            (iff (not (fq684-ram-erase-p k outs))
                 (and (equal (fq676-pin 'reset-low-seen k outs) 1)
                      (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                      (equal (fq676-pin 'reset-after-seen (+ 2 k) outs) 1)
                      (equal (fq676-pin 'clear-low-seen k outs) 0))))
   :hints (("Goal" :in-theory (e/d (fq684-ram-clock-p fq676-clock-p fq684-ram-erase-p
                                     fq684-ram-erase unsigned-byte-p acl2::integer-range-p)
                                    ((tau-system) fq468-clock))))
   :rule-classes nil))


(defthm fq684-g50-interruption-or-retirement
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (after (+ 2 k)) (cancel (fq684-ram-erase-p k outs)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs))
             (and (implies cancel
                           (and (not (fq684-active after outs))
                                (equal (fq676-pin 'tape-seen after outs) 0)
                                (equal (fq676-pin 'committed-seen after outs) 0)
                                (equal (fq684-tape reset (+ 1 n) outs) nil)))
                  (implies (and (fq684-active k outs) (not (fq684-active after outs)))
                           (or cancel
                               (and (equal (fq676-pin 'phase-seen after outs) 31)
                                    (equal (fq676-pin 'fail-seen after outs) 1))
                               (and (fq684-hold k outs)
                                    (equal (fq676-pin 'token-take-seen k outs) 1)
                                    (equal (fq676-pin 'phase-seen after outs) 0))))
                  (implies (and (fq684-hold k outs) (fq684-active after outs))
                           (and (fq684-hold after outs)
                                (equal (fq676-pin 'token-take-seen k outs) 0))))))
  :hints (("Goal"
           :use (fq684-g50-facts-at-cut
                 (:instance fq684-shell-exits (k (fq684-time reset n))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq684-keep (k (fq684-time reset n))
                            (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq684-ram-next))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-g50-step-decision-enters-replay-or-is-interrupted
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (decision (fq684-uart-decision (+ 2 reset) (1- n) k envs outs))
         (after (+ 2 k)))
    (implies (and (fq684-history reset n envs outs) (fq684-ram-clock-p k envs outs)
                  (equal (nth 1 decision) 1))
             (and (equal (fq676-pin 'step-take k outs) 1)
                  (equal (fq676-pin 'need-replay k outs) 1)
                  (equal (fq676-pin 'phase-seen k outs) 0)
                  (< (fq676-pin 'committed-seen k outs) (len (fq684-service reset n envs outs)))
                  (not (equal (fq676-pin 'phase-seen after outs) 11))
                  (implies (fq684-active after outs)
                           (equal (fq676-pin 'phase-seen after outs) 1))
                  (implies (and (not (fq684-ram-erase-p k outs))
                                (equal (fq676-pin 'clear-rise-seen (+ 1 k) outs) 0))
                           (or (equal (fq676-pin 'phase-seen after outs) 1)
                               (and (equal (fq676-pin 'phase-seen after outs) 31)
                                    (equal (fq676-pin 'fail-seen after outs) 1)))))))
  :hints (("Goal"
           :use (fq684-g50-facts-at-cut fq684-g50-service-from-reset
                 (:instance fq684-keep (k (fq684-time reset n))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq684-surviving-clock (k (fq684-time reset n))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-command-from-inputs
                    (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n))))
           :in-theory (e/d (fq684-history fq676-transfer-result-p fq676-step-effect)
                           ((tau-system) fq468-outputs nth fq684-service))
           :do-not-induct t))
  :rule-classes nil)
