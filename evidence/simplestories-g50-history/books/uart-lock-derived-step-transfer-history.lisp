(in-package "SV")

(include-book "uart-shell-derived-step-transfer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "guarded-model-lock-release-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq565-uart-shell-service-without-active-at (k outs)
  (list (fq565-uart-shell-service-pin 'failed-seen k outs)
        (fq565-uart-shell-service-pin 'append-ready-seen k outs)
        (fq565-uart-shell-service-pin 'step-ready-seen k outs)
        (fq565-uart-shell-service-pin 'result-seen k outs)))

(defund fq565-uart-shell-with-lock-clock (k envs outs)
  (b* (((list fault append-ready step-ready result) (fq565-uart-shell-service-without-active-at k outs)))
    (and (fq565-board-lock-release-clock 1 k envs outs)
         (fq468-uart-rx-samples-with-reset 1 k envs outs)
         (fq468-uart-request-prefix-sampled-clock 1 k envs outs)
         (unsigned-byte-p 1 (fq468-uart-rx-pad-input k envs))
         (fq468-clock (fq565-uart-transmit-control-ports-fsm-constraints) k envs outs)
         (fq468-clock (fq565-uart-bridge-control-ports-fsm-constraints) k envs outs)
         (fq468-clock (fq565-uart-refusal-ports-fsm-constraints) k envs outs)
         (lhprobe-constraintlist-overridemux-eval
          (fq565-uart-shell-service-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (unsigned-byte-p 1 fault) (unsigned-byte-p 1 append-ready)
         (unsigned-byte-p 1 step-ready) (unsigned-byte-p 1 result))))

(defun fq565-uart-shell-with-lock-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-shell-with-lock-clock k envs outs)
         (fq565-uart-shell-with-lock-window (1- n) (+ 2 k) envs outs))))

(defun fq565-uart-shell-service-without-active-window (n k outs)
  (if (zp n)
      nil
    (cons (fq565-uart-shell-service-without-active-at k outs)
          (fq565-uart-shell-service-without-active-window (1- n) (+ 2 k) outs))))

(defun fq565-uart-shell-service-with-modeled-activation (lock-history shell snapshot)
  (if (endp lock-history)
      nil
    (b* (((list pad terminal) (car lock-history)))
      (cons (cons (logtail 1 (third snapshot)) (car shell))
            (fq565-uart-shell-service-with-modeled-activation
             (cdr lock-history) (cdr shell) (fq565-board-lock-release-step pad terminal snapshot))))))

(local
 (defthm fq565-uart-and-lock-probes-share-the-activation-signal
   (equal (fq565-uart-shell-service-pin 'active-seen k outs)
          (fq565-board-lock-release-pin 'active k outs))
   :hints (("Goal"
            :in-theory (e/d (fq565-uart-shell-service-pin fq565-board-lock-release-pin fq468-projection-tile-pin
                             (:e fq565-uart-shell-service-ports-fsm-output-map)
                             (:e fq565-board-lock-release-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-uart-shell-and-lock-clock-use-the-same-machine-activation
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-board-lock-release-at k outs))
        (end (fq565-board-lock-release-at (+ 2 k) outs)))
     (implies (and (natp k) (fq565-uart-shell-with-lock-clock k envs outs)
                   (fq565-board-lock-release-defined-p snapshot))
              (and (fq565-uart-with-shell-clock k envs outs)
                   (equal (fq565-uart-shell-service-at k outs)
                          (cons (logtail 1 (third snapshot)) (fq565-uart-shell-service-without-active-at k outs)))
                   (fq565-board-lock-release-defined-p end)
                   (equal end (fq565-board-lock-release-step
                               (fq565-board-lock-pad k envs)
                               (fq565-board-lock-release-pin 'terminal-seen k outs) snapshot)))))
   :hints (("Goal"
            :use ((:instance fq565-g50-machine-activation-and-release-state-follow-the-guarded-lock-history (n 1))
                  (:instance fq565-uart-and-lock-probes-share-the-activation-signal (outs (fq468-outputs envs initst)))
                  (:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 1) (acl2::size 1)
                    (acl2::i (third (fq565-board-lock-release-at k (fq468-outputs envs initst))))))
            :expand ((fq565-board-lock-release-window 1 k envs (fq468-outputs envs initst))
                     (fq565-board-lock-release-window 0 (+ 2 k) envs (fq468-outputs envs initst))
                     (fq565-board-lock-history 1 k envs (fq468-outputs envs initst))
                     (fq565-board-lock-history 0 (+ 2 k) envs (fq468-outputs envs initst))
                     (fq565-observed-machine-active-history 1 k (fq468-outputs envs initst))
                     (fq565-observed-machine-active-history 0 (+ 2 k) (fq468-outputs envs initst)))
            :in-theory (e/d (fq565-uart-shell-with-lock-clock fq565-uart-with-shell-clock
                             fq565-uart-shell-service-at fq565-uart-shell-service-without-active-at
                             fq565-uart-shell-service-defined-p fq565-board-lock-release-defined-p)
                            ((tau-system) fq468-outputs fq565-board-lock-release-clock fq565-board-lock-release-at
                             fq565-board-lock-release-pin fq565-board-lock-release-step fq565-board-lock-pad
                             fq565-uart-shell-service-pin logtail unsigned-byte-p bitops::unsigned-byte-p-of-logtail))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-uart-shell-history-uses-activation-derived-from-the-lock-history
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-board-lock-release-at k outs))
       (history (fq565-board-lock-history n k envs outs))
       (end (fq565-board-lock-release-at (+ k (* 2 n)) outs)))
    (implies (and (natp n) (natp k) (fq565-uart-shell-with-lock-window n k envs outs)
                  (fq565-board-lock-release-defined-p snapshot))
             (and (fq565-uart-with-shell-window n k envs outs)
                  (equal (fq565-uart-shell-service-window n k outs)
                         (fq565-uart-shell-service-with-modeled-activation
                          history (fq565-uart-shell-service-without-active-window n k outs) snapshot))
                  (fq565-board-lock-release-defined-p end)
                  (equal end (fq565-board-lock-run history snapshot)))))
  :hints (("Goal"
           :induct (fq565-uart-shell-with-lock-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-shell-with-lock-clock fq565-uart-with-shell-clock
                               fq565-board-lock-release-defined-p fq565-board-lock-release-at fq565-board-lock-release-pin
                               fq565-board-lock-release-step fq565-board-lock-pad logtail
                               fq565-uart-shell-service-at fq565-uart-shell-service-without-active-at)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq565-uart-shell-and-lock-clock-use-the-same-machine-activation
           :do-not-induct t))
  :rule-classes nil)

(defund fq565-uart-shell-with-lock-reset-clock (reset envs outs)
  (and (fq565-uart-with-serializer-reset-clock reset envs outs)
       (fq565-board-lock-release-clock 0 reset envs outs)))

(local
 (defthm fq565-uart-lock-history-reset-and-offsets-are-natural
   (implies (and (natp reset) (natp before))
            (and (natp (+ 2 reset)) (natp (+ (+ 2 reset) (* 2 before)))))
   :rule-classes nil))

(defthm fq565-g50-uart-shell-history-uses-activation-derived-from-board-reset
  (b* ((outs (fq468-outputs envs initst))
       (k (+ 2 reset))
       (history (fq565-board-lock-history n k envs outs))
       (end (fq565-board-lock-release-at (+ k (* 2 n)) outs)))
    (implies (and (natp reset) (natp n)
                  (fq565-uart-shell-with-lock-reset-clock reset envs outs)
                  (fq565-uart-shell-with-lock-window n k envs outs))
             (and (fq565-uart-with-shell-window n k envs outs)
                  (equal (fq565-uart-shell-service-window n k outs)
                         (fq565-uart-shell-service-with-modeled-activation
                          history (fq565-uart-shell-service-without-active-window n k outs) '(0 0 0)))
                  (fq565-board-lock-release-defined-p end)
                  (equal end (fq565-board-lock-run history '(0 0 0))))))
  :hints (("Goal"
           :use ((:instance fq565-uart-lock-history-reset-and-offsets-are-natural (before 0))
                 (:instance fq565-g50-machine-activation-history-is-derived-from-reset-lock-and-terminal-contacts (n 0))
                 (:instance fq565-g50-uart-shell-history-uses-activation-derived-from-the-lock-history (k (+ 2 reset))))
           :expand ((fq565-board-lock-release-window 0 (+ 2 reset) envs (fq468-outputs envs initst))
                    (fq565-board-lock-history 0 (+ 2 reset) envs (fq468-outputs envs initst)))
           :in-theory (e/d (fq565-uart-shell-with-lock-reset-clock)
                            ((tau-system) fq468-outputs fq565-board-lock-release-clock
                             fq565-uart-shell-with-lock-window fq565-board-lock-release-at
                             fq565-board-lock-release-defined-p fq565-uart-with-shell-window))
           :do-not-induct t))
  :rule-classes nil)

(defund fq565-uart-lock-rooted-step-window (reset before n envs outs)
  (b* ((start (+ 2 reset))
       (k (+ start (* 2 before))))
    (and (natp reset) (natp before) (natp n)
         (fq565-uart-shell-with-lock-reset-clock reset envs outs)
         (fq565-uart-shell-with-lock-window before start envs outs)
         (fq565-uart-shell-with-lock-window n k envs outs))))

(defund fq565-uart-lock-model-excludes-step-window (reset before n envs outs)
  (b* ((start (+ 2 reset))
       (k (+ start (* 2 before)))
       (prior-lock (fq565-board-lock-history before start envs outs))
       (prior-shell (fq565-uart-shell-service-with-modeled-activation
                     prior-lock (fq565-uart-shell-service-without-active-window before start outs) '(0 0 0)))
       (lock-at-k (fq565-board-lock-run prior-lock '(0 0 0)))
       (uart-at-k (fq565-uart-run-with-shell (fq468-uart-rx-input-window before start envs)
                                           prior-shell *fq565-uart-initial-with-serializer*))
       (shell (fq565-uart-shell-service-with-modeled-activation
               (fq565-board-lock-history n k envs outs)
               (fq565-uart-shell-service-without-active-window n k outs) lock-at-k)))
    (fq565-uart-shell-model-excludes-step (fq468-uart-rx-input-window n k envs) shell uart-at-k)))

(defthm fq565-g50-the-lock-rooted-uart-model-determines-step-free-windows
  (b* ((outs (fq468-outputs envs initst))
       (k (+ (+ 2 reset) (* 2 before))))
    (implies (fq565-uart-lock-rooted-step-window reset before n envs outs)
             (equal (fq565-shell-no-step-transfer-prefix n k outs)
                    (fq565-uart-lock-model-excludes-step-window reset before n envs outs))))
  :hints (("Goal"
           :use (fq565-uart-lock-history-reset-and-offsets-are-natural
                 (:instance fq565-g50-uart-shell-history-uses-activation-derived-from-board-reset (n before))
                 (:instance fq565-g50-uart-shell-history-uses-activation-derived-from-the-lock-history
                   (k (+ (+ 2 reset) (* 2 before))))
                 fq565-g50-reset-rx-and-the-native-shell-determine-the-uart-step-free-windows)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq565-uart-lock-rooted-step-window fq565-uart-lock-model-excludes-step-window
                                        fq565-uart-shell-with-lock-reset-clock))
           :do-not-induct t))
  :rule-classes nil)
