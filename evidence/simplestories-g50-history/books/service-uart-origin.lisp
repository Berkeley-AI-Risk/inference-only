(in-package "SV")

(include-book "service-uart-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-ledger" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The RAM log starts one clock earlier than the UART history. Its index
; i corresponds to UART ordinal i-1. Track the log's actual opening index,
; even through a fault that leaves the bridge waiting for a reply.
(defund fq684-uart-origin-p (reset i envs outs)
  (let* ((k (fq684-time reset i))
         (decision (fq684-uart-decision (+ 2 reset) (1- i) k envs outs)))
    (and (posp i)
         (fq684-uart-history-p (+ 2 reset) (1- i) k envs outs)
         (fq684-uart-step-accepted-p k outs)
         (equal (fq684-uart-pin 'failed-seen k outs) 0)
         (equal (fq676-pin 'step-take k outs) 1)
         (equal (nth 1 decision) 1))))

(local
 (defthm fq684-uart-last-step-changes-only-on-step
   (let* ((k (fq684-time reset n))
          (prior (nth 0 (fq684-transcript reset n outs))))
     (implies (natp n)
              (equal (nth 0 (fq684-transcript reset (+ 1 n) outs))
                     (if (equal (fq676-pin 'step-take k outs) 1) n prior))))
   :hints (("Goal"
            :expand (fq684-transcript reset (+ 1 n) outs)
            :in-theory (e/d (fq684-action fq684-observe nth)
                            ((tau-system) fq684-transcript))
            :do-not-induct t))
   :rule-classes nil))

; A raw STEP on the preceding edge cannot inherit a pending request.
; Hence a new pending interval requires the outer step-ready gate too.
(local
 (defthm fq684-uart-wait-owner-case
   (let* ((outs (fq468-outputs envs initst))
          (k (fq684-time reset n)))
     (implies (and (posp n)
                   (fq684-uart-history-p (+ 2 reset) (1- n) k envs outs)
                   (fq684-uart-pending-p (+ 2 k) outs))
              (if (equal (fq676-pin 'step-take k outs) 1)
                  (fq684-uart-origin-p reset n envs outs)
                (fq684-uart-pending-p k outs))))
   :hints (("Goal"
            :use ((:instance fq684-uart-step-wait-and-result-capture
                   (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                  (:instance fq684-uart-capture-and-step-ownership
                   (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                  (:instance fq684-uart-command-from-inputs
                   (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                  (:instance fq684-uart-shell-observers-agree
                   (k (fq684-time reset n)) (outs (fq468-outputs envs initst))))
            :in-theory (union-theories (theory 'minimal-theory)
                         '(fq684-uart-origin-p fq684-uart-step-accepted-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-wait-owner-advance
   (let* ((outs (fq468-outputs envs initst))
          (k (fq684-time reset n))
          (i (nth 0 (fq684-transcript reset n outs)))
          (next (nth 0 (fq684-transcript reset (+ 1 n) outs))))
     (implies (and (posp n)
                   (fq684-uart-history-p (+ 2 reset) (1- n) k envs outs)
                   (implies (fq684-uart-pending-p k outs)
                            (and (< i n) (fq684-uart-origin-p reset i envs outs)))
                   (fq684-uart-pending-p (+ 2 k) outs))
              (and (< next (+ 1 n)) (fq684-uart-origin-p reset next envs outs))))
   :hints (("Goal"
            :cases ((equal (fq676-pin 'step-take (fq684-time reset n)
                                      (fq468-outputs envs initst)) 1))
            :use (fq684-uart-wait-owner-case
                  (:instance fq684-uart-last-step-changes-only-on-step
                   (outs (fq468-outputs envs initst))))
            :in-theory (disable (tau-system) fq468-outputs fq684-transcript nth)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-uart-aligned-prefix
   (implies (and (posp j)
                 (fq684-uart-history-p (+ 2 reset) j (fq684-time reset (+ 1 j)) envs outs))
            (fq684-uart-history-p (+ 2 reset) (1- j) (fq684-time reset j) envs outs))
   :hints (("Goal"
            :use ((:instance fq684-uart-history-prefix
                   (reset (+ 2 reset)) (n j) (k (fq684-time reset (+ 1 j))) (i (1- j))))
            :in-theory (e/d (fq684-time) ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq684-uart-prefix-induct (j)
   (if (zp j) 0 (+ 1 (fq684-uart-prefix-induct (1- j))))))

(local
 (defthm fq684-uart-wait-owner-every-prefix
   (let* ((outs (fq468-outputs envs initst))
          (k (fq684-time reset (+ 1 j)))
          (i (nth 0 (fq684-transcript reset (+ 1 j) outs))))
     (implies (and (natp j)
                   (fq684-uart-history-p (+ 2 reset) j k envs outs)
                   (fq684-uart-pending-p k outs))
              (and (< i (+ 1 j)) (fq684-uart-origin-p reset i envs outs))))
   :hints (("Goal"
            :induct (fq684-uart-prefix-induct j)
            :in-theory (e/d (fq684-time)
                            ((tau-system) fq468-outputs fq684-transcript nth))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq684-uart-aligned-prefix (outs (fq468-outputs envs initst)))
                  (:instance fq684-uart-wait-owner-advance (n j)))
            :do-not-induct t)
           ("Subgoal *1/1"
            :use ((:instance fq684-uart-reset-has-no-owner
                   (reset (+ 2 reset)) (k (fq684-time reset 1))))
            :do-not-induct t))
   :rule-classes nil))

; The UART premise alone pins down the last raw STEP in the RAM log.
; No separate health, progress, replay or output assumption is needed.
(defthm fq684-uart-pending-has-accepted-origin
  (let* ((outs (fq468-outputs envs initst))
         (k (fq684-time reset n))
         (i (nth 0 (fq684-transcript reset n outs)))
         (start (fq684-time reset i))
         (decision (fq684-uart-decision (+ 2 reset) (1- i) start envs outs)))
    (implies (and (posp n)
                  (fq684-uart-history-p (+ 2 reset) (1- n) k envs outs)
                  (fq684-uart-pending-p k outs))
             (and (posp i) (< i n)
                  (fq684-uart-history-p (+ 2 reset) (1- i) start envs outs)
                  (fq684-uart-step-accepted-p start outs)
                  (equal (fq684-uart-pin 'failed-seen start outs) 0)
                  (equal (fq676-pin 'step-take start outs) 1)
                  (equal (nth 1 decision) 1))))
  :hints (("Goal"
           :use ((:instance fq684-uart-wait-owner-every-prefix (j (1- n))))
           :in-theory (e/d (fq684-uart-origin-p)
                           ((tau-system) fq468-outputs fq684-transcript nth))
           :do-not-induct t))
  :rule-classes nil)
