(in-package "SV")

(include-book "final-rms-divider-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-final-rms-divider-phase-window (n k lane outs)
  (if (zp n)
      t
    (and (equal (fqdf-p 'phase-seen k outs) 10)
         (equal (fqdf-p 'idx-seen k outs) lane)
         (fq468-final-rms-divider-phase-window (1- n) (+ 2 k) lane outs))))

(local
 (defthm fq468-final-rms-divider-phase-history-preserves-widths
   (implies (fqdf-typed lane sh q r d neg)
            (fqdf-typed lane (bw-next-shift sh) (bh-quot q r sh d) (bh-reduce r sh d) d neg))
   :hints (("Goal" :use bw-register-step-widths
            :in-theory (union-theories '(fqdf-typed) (theory 'minimal-theory))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-divider-phase-window-for-one-observation
   (equal (fq468-final-rms-divider-phase-window 1 k lane outs)
          (and (equal (fqdf-p 'phase-seen k outs) 10)
               (equal (fqdf-p 'idx-seen k outs) lane)))
   :hints (("Goal"
            :expand ((fq468-final-rms-divider-phase-window 1 k lane outs)
                     (fq468-final-rms-divider-phase-window 0 (+ 2 k) lane outs))))))

(defthm fq468-g50-final-rms-divider-holds-its-lane-for-all-digit-and-response-clocks
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (posp n) (<= n 28) (natp k)
                  (fqdj-window n k envs outs)
                  (fqdf-typed lane sh q r d neg)
                  (fqdf-active n k lane sh q r d neg outs))
             (fq468-final-rms-divider-phase-window (+ 1 n) k lane outs)))
  :hints (("Goal"
           :induct (fqdj-induct n k sh q r d)
           :in-theory (disable fqdf-active fqdf-health fqdf-typed fqdf-reply fqdf-p
                               g50-candidate-board-fsm fsm-eval fq468-outputs
                               bw-next-shift bh-quot bh-reduce bh-round)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fqdf-g50-advances-one-digit fq468-final-rms-divider-phase-history-preserves-widths)
           :expand ((:free (outs) (fq468-final-rms-divider-phase-window (+ 1 n) k lane outs))
                    (:free (outs) (fqdj-window n k envs outs)))
           :in-theory (e/d (fqdf-active) (fqdf-p))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use fqdf-g50-last-digit-raises-rounded-response
           :expand ((:free (outs) (fq468-final-rms-divider-phase-window 2 k lane outs))
                    (:free (outs) (fqdj-window 1 k envs outs))
                    (:free (outs) (fqdj-window 0 (+ 2 k) envs outs)))
           :in-theory (e/d (fqdf-active fqdf-reply) (fqdf-p))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-divider-admission-has-typed-operands
   (let* ((num (loghead 64 (ash (logext 16 word) 12)))
          (sh (loghead 64 (ash (bh-mag num) 36)))
          (neg (if (logbitp 63 num) 1 0)))
     (implies (fqdf-start k lane word den envs outs)
              (fqdf-typed lane sh 0 0 den neg)))
   :hints (("Goal"
            :in-theory (e/d (fqdf-start fqdf-typed unsigned-byte-p integer-range-p)
                            (fqdf-health fqdf-gamma fqdf-p bh-mag loghead logext ash logbitp))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-divider-admission-owns-its-29-clock-phase-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (fqdf-start k lane word den envs outs)
                  (fqdj-window 28 (+ 2 k) envs outs))
             (fq468-final-rms-divider-phase-window 29 (+ 2 k) lane outs)))
  :hints (("Goal"
           :use (fqdf-g50-accepts-both-selected-operands
                 (:instance fq468-final-rms-divider-admission-has-typed-operands
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-rms-divider-holds-its-lane-for-all-digit-and-response-clocks
                            (n 28) (k (+ 2 k)) (d den) (q 0) (r 0)
                            (sh (loghead 64 (ash (bh-mag (loghead 64 (ash (logext 16 word) 12))) 36)))
                            (neg (if (logbitp 63 (loghead 64 (ash (logext 16 word) 12))) 1 0))))
           :in-theory (disable fq468-outputs g50-candidate-board-fsm fsm-eval fqdf-start fqdf-typed
                               fqdf-health fqdf-active fqdf-gamma fqdf-p fqdj-window
                               fq468-final-rms-divider-phase-window logext loghead ash bh-mag logbitp)
           :do-not-induct t))
  :rule-classes nil)
