(in-package "SV")
(include-book "uart-machine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The proof run projects observation wires only. Every next-state
; equation is evaluated at both clock levels.
(defthm a644-fsm-reduction
  (let* ((e (fsm-step-env in prev (fsm->nextstate fsm)))
         (tap (svex-alist-reduce names (fsm->values fsm))))
    (and (equal (svex-alist-eval tap e)
                (svex-env-reduce names (fsm-step-outs in prev fsm)))
         (equal (svex-alist-eval (fsm->nextstate fsm) e)
                (fsm-step in prev (fsm->nextstate fsm)))))
  :hints (("Goal" :in-theory (enable fsm-step-outs fsm-step)))
  :rule-classes nil)

(defthm a644-reduce-lhs
  (implies (and (svarlist-p names) (subsetp-equal (lhs-vars lhs) names))
           (equal (lhs-eval-zx lhs (svex-env-reduce names env))
                  (lhs-eval-zx lhs env)))
  :hints (("Goal" :induct (lhs-vars lhs)
                  :in-theory (enable lhs-vars lhatom-vars lhatom-eval-zero)
                  :expand ((:free (env) (lhs-eval-zx lhs env))))))

(defthm a644-projection-complete
  (and (svarlist-p *a644-wires*)
       (subsetp-equal (a644-probe-vars *a644-taps*) *a644-wires*)
       (equal (len *a644-keys*) 2417)
       (equal (len *a644-view*) 238))
  :rule-classes nil)

; The non-executable SVTV override-test equivalence follows from a
; decidable condition. Reject even inactive override-test keys.
(local
 (defthm a644-no-test-lookup
   (implies (and (a644-normal-env x) (svar-override-p k :test))
            (equal (svex-env-lookup k x) (4vec-x)))
   :hints (("Goal" :induct (a644-normal-env x)
                   :in-theory (enable svex-env-lookup)))))

(local
 (defthm a644-no-test-env
   (implies (a644-normal-env x) (svex-envs-ovtestsimilar x nil))
   :hints (("Goal" :in-theory (enable svex-envs-ovtestsimilar)))))

(defthm a644-override-tests-absent
  (implies (a644-plain (take 3 x))
           (svex-envlists-ovtestsimilar (take 3 x) '(nil nil nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)
                  :expand ((take 3 x) (take 2 (cdr x)) (take 1 (cddr x))))))

(in-theory (disable a644-normal-env a644-plain
                    svex-envlists-ovtestsimilar take nthcdr nth
                    lhprobe-constraintlist-overridemux-eval lhs-eval-zx
                    unsigned-byte-p fsm-eval))

(defthm a644-implies-z641-count-clock
  (implies (a644-z641-count-clock phase envs outs)
           (z641-count-clock phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-count-clock z641-count-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-operating
  (implies (a644-z641-operating phase envs outs)
           (z641-operating phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-operating z641-operating z641-count-clock a644-z641-count-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-start
  (implies (a644-z641-start phase envs outs)
           (z641-start phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-start z641-start z641-count-clock a644-z641-count-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-port-clock
  (implies (a644-z641-port-clock phase envs outs)
           (z641-port-clock phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-port-clock z641-port-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-port-start
  (implies (a644-z641-port-start envs outs)
           (z641-port-start envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-port-start z641-port-start z641-port-clock a644-z641-port-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-service
  (implies (a644-z641-service phase envs outs)
           (z641-service phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-service z641-service z641-port-clock a644-z641-port-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-launch-clock
  (implies (a644-z641-launch-clock phase envs outs)
           (z641-launch-clock phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-launch-clock z641-launch-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-selection
  (implies (a644-z641-selection p epoch row phase envs outs)
           (z641-selection p epoch row phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-selection z641-selection z641-launch-clock a644-z641-launch-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-label-clock
  (implies (a644-z641-label-clock phase envs outs)
           (z641-label-clock phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-label-clock z641-label-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-label-edgep
  (implies (a644-z641-label-edgep phase envs outs)
           (z641-label-edgep phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-label-edgep z641-label-edgep z641-label-clock a644-z641-label-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-scan
  (implies (a644-z641-scan phase envs outs)
           (z641-scan phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-scan z641-scan z641-label-edgep a644-z641-label-edgep z641-label-clock a644-z641-label-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-offer
  (implies (a644-z641-offer addr phase envs outs)
           (z641-offer addr phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-offer z641-offer z641-label-edgep a644-z641-label-edgep z641-label-clock a644-z641-label-clock)))
  :rule-classes nil)

(defthm a644-implies-z641-receptive
  (implies (a644-z641-receptive phase envs outs)
           (z641-receptive phase envs outs))
  :hints (("Goal" :in-theory (enable a644-z641-receptive z641-receptive z641-label-edgep a644-z641-label-edgep z641-label-clock a644-z641-label-clock)))
  :rule-classes nil)

(defthm a644-implies-d491-clock
  (implies (a644-d491-clock phase envs outs)
           (d491-clock phase envs outs))
  :hints (("Goal" :in-theory (enable a644-d491-clock d491-clock)))
  :rule-classes nil)

(defthm a644-implies-d491-clear-byte
  (implies (a644-d491-clear-byte phase envs outs)
           (d491-clear-byte phase envs outs))
  :hints (("Goal" :in-theory (enable a644-d491-clear-byte d491-clear-byte)))
  :rule-classes nil)

; No checkpoint is an initial condition. Repeated block evaluation
; is equal to a single recursion starting with the all-zero origin.
(in-theory (disable a644-input a644-ins a644-phase a644-sample
                    a644-transaction a644-sweep z641-open z641-add
                    a644-wallet a644-finished
                    (:executable-counterpart a644-block)
                    (:executable-counterpart a644-sweep)))

(defthm a644-one-first
  (implies (posp n)
           (equal (a644-block n s)
                  (a644-block (1- n) (a644-block 1 s))))
  :hints (("Goal" :in-theory (enable a644-block)
                  :expand ((:free (a b c d e) (a644-sweep 1 a b c d e))
                           (:free (a b c d e) (a644-sweep 0 a b c d e))
                           (:free (a b c d e) (a644-sweep n a b c d e)))
                  :do-not-induct t))
  :rule-classes nil)

(local
 (defun a644-join-ind (n s)
   (if (zp n) s
     (a644-join-ind (1- n) (a644-block 1 s)))))

(defthm a644-join
  (implies (and (natp n) (natp m))
           (equal (a644-block m (a644-block n s))
                  (a644-block (+ n m) s)))
  :hints (("Goal" :induct (a644-join-ind n s))
          ("Subgoal *1/1"
           :in-theory (enable a644-block)
           :expand ((:free (a b c d e) (a644-sweep 0 a b c d e))))
          ("Subgoal *1/2"
           :use ((:instance a644-one-first)
                 (:instance a644-one-first (n (+ n m))))))
  :rule-classes nil)

(defthm a644-stopped
  (implies (not (equal (car s) :passed))
           (equal (a644-block m s) s))
  :hints (("Goal" :in-theory (enable a644-block))))

(defthm a644-prefix-ok
  (implies (and (natp n) (natp i) (<= i n)
                (equal (car (a644-block n s)) :passed))
           (equal (car (a644-block i s)) :passed))
  :hints (("Goal" :use ((:instance a644-join (n i) (m (- n i))))))
  :rule-classes nil)

(defund a644-low (s)
  (b* (((list tick rsp data & &) (third s)))
    (mv-let (pins mid) (a644-phase (a644-input tick 0 rsp data) (second s) *a644-view*)
      (declare (ignore mid)) pins)))

(defund a644-inputs-at (s next)
  (b* (((list tick rsp data & &) (third s)))
    (a644-ins (a644-input tick 0 rsp data) (a644-input tick 1 rsp data)
              (third next))))

(defthm a644-checked-step
  (let ((next (a644-block 1 s)))
    (implies (equal (car next) :passed)
             (and (equal (car s) :passed)
                  (equal (a644-sample (car (third s)) (a644-inputs-at s next)
                                      (list (a644-low s)) (fourth s) (fifth s))
                         nil)
                  (equal (third next)
                         (mv-nth 0 (a644-transaction (car (third s)) (a644-low s)
                                                    *a644-imgfa-src* (fourth (third s))
                                                    (fifth (third s)))))
                  (equal (mv-nth 1 (a644-transaction (car (third s)) (a644-low s)
                                                    *a644-imgfa-src* (fourth (third s))
                                                    (fifth (third s))))
                         nil))))
  :hints (("Goal" :in-theory (enable a644-block a644-inputs-at a644-low)
                  :expand ((:free (a b c d e) (a644-sweep 1 a b c d e))
                           (:free (a b c d e) (a644-sweep 0 a b c d e)))
                  :do-not-induct t))
  :rule-classes nil)

(local
 (defthm a644-endpoint-progress
   (implies (not (mv-nth 1 (a644-transaction i pins model kv held)))
            (equal (car (mv-nth 0 (a644-transaction i pins model kv held)))
                   (+ 1 i)))
   :hints (("Goal" :in-theory (enable a644-transaction a644-wallet)
                   :do-not-induct t))))

(defthm a644-step-tick
  (implies (equal (car (a644-block 1 s)) :passed)
           (equal (car (third (a644-block 1 s))) (+ 1 (car (third s)))))
  :hints (("Goal" :use (a644-checked-step)))
  :rule-classes nil)

(local (defun a644-less (i) (if (zp i) 0 (a644-less (1- i)))))

(defthm a644-running-time
  (implies (and (natp i) (natp (car (third s))) (equal (car (a644-block i s)) :passed))
           (equal (car (third (a644-block i s))) (+ i (car (third s)))))
  :hints (("Goal" :induct (a644-less i))
          ("Subgoal *1/1" :in-theory (enable a644-block)
           :expand ((:free (a b c d e) (a644-sweep 0 a b c d e))))
          ("Subgoal *1/2"
           :use ((:instance a644-join (n (1- i)) (m 1))
                 (:instance a644-prefix-ok (n i) (i (1- i)))
                 (:instance a644-step-tick (s (a644-block (1- i) s))))))
  :rule-classes nil)


; The arguments of the existing pin predicates are taken from the actual
; pre-edge observation. Rebase the physical sample at phase 0 on each clock.
(in-theory (disable a644-service a644-earlier a644-launch a644-low
                    a644-inputs-at d491-pin a644-z641-receptive z641-label
                    d491-snapshot d491-transfer d491-handshakes d491-station
                    d491-phase d491-pulse d491-age d491-public
                    (:executable-counterpart a644-low)
                    (:executable-counterpart a644-inputs-at)))

(defthm a644-sample-drain
  (let* ((k (- i *a644-issue*))
         (phase (d491-phase k *a644-c* *a644-d*)))
    (implies (and (natp i) (<= *a644-issue* i) (<= i (+ 10 *a644-reply*))
                  (not (a644-sample i ins obs ledger owners)))
             (and (d491-station k (- (* 2 k)) *a644-c* *a644-d*
                                6 0 589 0 6 0 *a644-word* obs)
                  (d491-snapshot phase 0 (d491-age k *a644-c* 589) 0 obs)
                  (implies (equal i *a644-clear-edge*) (d491-public 0 obs))
                  (implies (< i (+ 10 *a644-reply*))
                           (and (d491-transfer k (- (* 2 k)) *a644-c* *a644-d* obs)
                                (a644-service k ins obs)
                                (d491-handshakes phase (d491-pulse k *a644-c*)
                                                 (d491-pulse k *a644-d*) 0 obs))))))
  :hints (("Goal" :in-theory (enable a644-sample) :do-not-induct t))
  :rule-classes nil)

(defthm a644-sample-launch
  (implies (and (natp i) (<= *a644-start* i) (< i *a644-issue*)
                (not (a644-sample i ins obs ledger owners)))
           (and (a644-earlier i ins obs)
                (implies (<= *a644-selection* i)
                         (a644-launch (- i *a644-selection*) ins obs))))
  :hints (("Goal" :in-theory (enable a644-sample) :do-not-induct t))
  :rule-classes nil)


; At either phase, only the observation map varies. State updates are
; identical even on the high phase where we request no observations.
(defthm a644-phase-correct
  (equal (mv-nth 1 (a644-phase in prev probes))
         (fsm-step in prev *a644-next*))
  :hints (("Goal" :in-theory (enable a644-phase fsm-step)))
  :rule-classes nil)

(defthm a644-low-correct
  (let* ((m (third s))
         (in (a644-input (first m) 0 (second m) (third m))))
    (equal (a644-low s)
           (svex-env-reduce *a644-wires*
                            (fsm-step-outs in (second s) (g50-candidate-board-fsm)))))
  :hints (("Goal" :use ((:instance a644-fsm-reduction
                         (prev (second s))
                         (in (a644-input (first (third s)) 0
                                         (second (third s)) (third (third s))))
                         (fsm (g50-candidate-board-fsm)) (names *a644-wires*)))
                  :in-theory (e/d (a644-low a644-phase
                                   (:executable-counterpart g50-candidate-board-fsm))
                                  (svex-alist-eval-of-svex-alist-reduce))))
  :rule-classes nil)

(defthm a644-state-step
  (let* ((m (third s))
         (lo (a644-input (first m) 0 (second m) (third m)))
         (hi (a644-input (first m) 1 (second m) (third m)))
         (mid (fsm-step lo (second s) *a644-next*)))
    (implies (equal (car (a644-block 1 s)) :passed)
             (equal (second (a644-block 1 s)) (fsm-step hi mid *a644-next*))))
  :hints (("Goal" :in-theory (enable a644-block a644-phase fsm-step)
                  :expand ((:free (a b c d e) (a644-sweep 1 a b c d e))
                           (:free (a b c d e) (a644-sweep 0 a b c d e)))
                  :do-not-induct t))
  :rule-classes nil)
