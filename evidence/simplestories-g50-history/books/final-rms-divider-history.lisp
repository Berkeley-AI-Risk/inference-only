(in-package "SV")
(include-book "final-rms-divider-protocol" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(in-theory (disable fqdf-p fqdf-health fqdf-gamma fqdf-start fqdf-active fqdf-reply fqdf-typed bw-answer bw-last-pair bw-next-shift bh-quot bh-reduce bh-round fsm-eval g50-candidate-board-fsm))
(defun fqdj-window (n k envs outs)
 (if (zp n) t (and (fqdf-health k envs outs) (fqdj-window (1- n) (+ 2 k) envs outs))))
(local (defthm fqdj-step-types
 (implies (fqdf-typed lane sh q r d neg)
    (fqdf-typed lane (bw-next-shift sh) (bh-quot q r sh d) (bh-reduce r sh d) d neg))
 :hints (("Goal" :use (bw-register-step-widths) :in-theory (union-theories '(fqdf-typed) (theory 'minimal-theory))))))

(defun fqdj-induct (n k sh q r d)
 (if (or (zp n) (equal n 1)) (list k sh q r)
   (fqdj-induct (1- n) (+ 2 k) (bw-next-shift sh) (bh-quot q r sh d) (bh-reduce r sh d) d)))
(local (defthm fqdj-answer-step
 (implies (posp n)
   (equal (bw-answer n sh q r d neg 0)
          (bw-answer (1- n) (bw-next-shift sh) (bh-quot q r sh d) (bh-reduce r sh d) d neg 0)))
 :hints (("Goal" :expand ((bw-last-pair n sh q r d))
          :in-theory (e/d (bw-answer) (bw-last-pair bh-round bh-quot bh-reduce bw-next-shift)) :do-not-induct t)) :rule-classes nil))
(local (defthm fqdj-final-value
 (equal (bw-answer 1 sh q r d neg 0)
        (bh-round (bh-quot q r sh d) (bh-reduce r sh d) d neg))
 :hints (("Goal" :expand ((bw-last-pair 1 sh q r d))
          :in-theory (e/d (bw-answer bw-last-pair) (bh-round bh-quot bh-reduce bw-next-shift))))))

(defthm fqdj-g50-live-loop-publishes-its-computed-reply
 (let ((outs (fq468-outputs envs initst)))
  (implies (and (posp n) (<= n 28) (natp k) (fqdj-window n k envs outs)
                (fqdf-typed lane sh q r d neg) (fqdf-active n k lane sh q r d neg outs))
    (fqdf-reply (+ k (* 2 n)) lane (bw-answer n sh q r d neg 0) outs)))
 :hints (("Goal" :induct (fqdj-induct n k sh q r d)
          :in-theory (e/d (fqdj-window) (fqdf-reply fqdf-active fqdf-typed fqdf-health bw-answer bw-last-pair
                      bw-next-shift bh-quot bh-reduce bh-round g50-candidate-board-fsm fsm-eval)))
         ("Subgoal *1/2" :use (fqdf-g50-advances-one-digit fqdj-answer-step)
          :do-not '(generalize eliminate-destructors) :do-not-induct t)
         ("Subgoal *1/1" :use (fqdf-g50-last-digit-raises-rounded-response) :do-not-induct t))
 :rule-classes nil)

(local (defthm fqdj-start-is-typed
 (implies (fqdf-start k lane word den envs outs)
  (let ((num (loghead 64 (ash (logext 16 word) 12))))
   (and (natp (+ 2 k)) (fqdf-typed lane (loghead 64 (ash (bh-mag num) 36)) 0 0 den (if (logbitp 63 num) 1 0))
        (unsigned-byte-p 16 word) (unsigned-byte-p 64 den) (posp den))))
 :hints (("Goal" :in-theory (e/d (fqdf-start fqdf-typed fqdf-health fq468-clock unsigned-byte-p integer-range-p natp)
           (fqdf-p bh-mag loghead logext ash)) :do-not-induct t))))
(defthm fqdj-selected-signed-word-returns-the-exact-model-quotient
 (let ((outs (fq468-outputs envs initst)))
  (implies (and (fqdf-start k lane word den envs outs) (fqdj-window 28 (+ 2 k) envs outs))
   (and (equal (fqdf-p 'request k outs) 1) (equal (fqdf-p 'ready k outs) 1)
        (equal (fqdf-p 'nin k outs) (loghead 64 (ash (logext 16 word) 12)))
        (equal (fqdf-p 'din k outs) den)
        (fqdf-reply (+ 58 k) lane (loghead 64 (acl2::ssv-rne-div (ash (logext 16 word) 12) den)) outs))))
 :hints (("Goal" :use (fqdf-g50-accepts-both-selected-operands
     (:instance fqdj-start-is-typed (outs (fq468-outputs envs initst)))
     (:instance fqdj-g50-live-loop-publishes-its-computed-reply
       (n 28) (k (+ 2 k)) (sh (loghead 64 (ash (bh-mag (loghead 64 (ash (logext 16 word) 12))) 36)))
       (q 0) (r 0) (d den) (neg (if (logbitp 63 (loghead 64 (ash (logext 16 word) 12))) 1 0)))
     (:instance bw-28-word-iterations-round-to-the-model-on-every-lane (d den)))
    :in-theory (union-theories '((:executable-counterpart posp) (:executable-counterpart natp) (:executable-counterpart <) acl2::associativity-of-+ acl2::commutativity-of-+ acl2::fold-consts-in-+ (:executable-counterpart binary-+) (:executable-counterpart binary-*)) (theory 'minimal-theory)) :do-not-induct t)) :rule-classes nil)
(defthm fqdj-selected-response-is-stored-clipped-for-the-gamma-multiply
 (let* ((outs (fq468-outputs envs initst)) (result (loghead 64 (acl2::ssv-rne-div (ash (logext 16 word) 12) den))))
  (implies (and (fqdf-start k lane word den envs outs) (fqdj-window 28 (+ 2 k) envs outs) (fqdf-health (+ 58 k) envs outs))
   (and (fqdf-reply (+ 58 k) lane result outs)
        (equal (fqdf-p 'consume (+ 58 k) outs) 1)
        (equal (fqdf-p 'phase-seen (+ 60 k) outs) 11) (equal (fqdf-p 'idx-seen (+ 60 k) outs) lane)
        (equal (fqdf-p 'normed-seen (+ 60 k) outs) (loghead 16 (max -32767 (min 32767 (logext 64 result)))))
        (equal (fqdf-p 'fault-seen (+ 60 k) outs) 0))))
 :hints (("Goal" :use (fqdj-selected-signed-word-returns-the-exact-model-quotient
      (:instance fqdf-g50-consumes-and-clips-the-response (k (+ 58 k))
        (res (loghead 64 (acl2::ssv-rne-div (ash (logext 16 word) 12) den)))))
  :in-theory (e/d (fqdf-start) (fqdf-health fqdf-gamma fqdf-p fqdf-reply fqdj-window acl2::ssv-rne-div logext loghead ash)) :do-not-induct t)) :rule-classes nil)
