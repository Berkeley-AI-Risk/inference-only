(in-package "SV")

(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq565-board-lock-release-step (pad terminal snapshot)
  (b* (((list meta sync release) snapshot))
    (list pad meta (if (and (equal sync 1) (equal terminal 0))
                       (if (equal (loghead 1 release) 0) 1 3)
                     0))))

(defsvtv$ fq565-board-lock-release-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low
    :inputs (("core_clk_i" 0) ("reset_n_i" rst-low) ("private_model_locked_i" pad-low))
    :overrides (("u_machine.model_lock_core_meta_q" meta :cond meta-c :output meta-seen)
                ("u_machine.model_lock_core_sync_q" sync :cond sync-c :output sync-seen)
                ("u_machine.u_machine.machine_release_q" release :cond release-c :output release-seen)
                ("u_machine.u_machine.root_terminal" terminal :cond terminal-c :output terminal-seen))
    :outputs (("u_machine.u_machine.machine_active" active)))
   (:label rise
    :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise) ("private_model_locked_i" pad-rise)))
   (:label after
    :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
    :outputs (("u_machine.model_lock_core_meta_q" next-meta)
              ("u_machine.model_lock_core_sync_q" next-sync)
              ("u_machine.u_machine.machine_release_q" next-release)))))

(def-svtv-data-export fq565-board-lock-release-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-board-lock-release-ports fq565-board-lock-release-data
     :svtv-spec fq565-board-lock-release-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-board-lock-release-live-algebra
     :svtv fq565-board-lock-release-ports :svtv-spec fq565-board-lock-release-spec
     :input-vars (pad-low pad-rise) :spec-override-vars () :override-vars (meta sync release terminal)
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :unsigned-byte-hyps t :output-vars (active next-meta next-sync next-release)
     :enable (fq565-board-lock-release-step)
     :concl (and (equal active (logtail 1 release))
                 (equal (list next-meta next-sync next-release)
                        (fq565-board-lock-release-step pad-low terminal (list meta sync release))))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-model-lock-synchronization-and-activation-follow-the-sampled-lock-and-terminal
     :svtv-spec-thmname fq565-board-lock-release-live-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-board-lock-release-reset-algebra
     :svtv fq565-board-lock-release-ports :svtv-spec fq565-board-lock-release-spec
     :input-vars (pad-low pad-rise rst-after) :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0))
     :unsigned-byte-hyps t :output-vars (next-meta next-sync next-release)
     :concl (equal (list next-meta next-sync next-release) '(0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-reset-initializes-the-model-lock-synchronizer-and-activation-state
     :svtv-spec-thmname fq565-board-lock-release-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq565-board-lock-release-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq565-board-lock-release-ports-fsm-output-map))) (nth k outs)))

(defund fq565-board-lock-release-at (k outs)
  (list (fq565-board-lock-release-pin 'meta-seen k outs)
        (fq565-board-lock-release-pin 'sync-seen k outs)
        (fq565-board-lock-release-pin 'release-seen k outs)))

(defund fq565-board-lock-release-defined-p (snapshot)
  (and (unsigned-byte-p 1 (first snapshot))
       (unsigned-byte-p 1 (second snapshot))
       (unsigned-byte-p 2 (third snapshot))))

(defund fq565-board-lock-pad (k envs)
  (lhs-eval-zx '("private_model_locked_i") (nth k envs)))

(defund fq565-board-lock-release-clock (reset k envs outs)
  (and (fq468-clock (fq565-board-lock-release-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) reset)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) reset)
       (let ((after (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs))))
         (if (equal reset 0) (unsigned-byte-p 1 after) (equal after 1)))
       (unsigned-byte-p 1 (fq565-board-lock-pad k envs))
       (unsigned-byte-p 1 (fq565-board-lock-pad (+ 1 k) envs))
       (or (equal reset 0)
           (unsigned-byte-p 1 (fq565-board-lock-release-pin 'terminal-seen k outs)))))

(defun fq565-board-lock-release-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-board-lock-release-clock 1 k envs outs)
         (fq565-board-lock-release-window (1- n) (+ 2 k) envs outs))))

(defun fq565-board-lock-history (n k envs outs)
  (if (zp n)
      nil
    (cons (list (fq565-board-lock-pad k envs) (fq565-board-lock-release-pin 'terminal-seen k outs))
          (fq565-board-lock-history (1- n) (+ 2 k) envs outs))))

(defun fq565-board-lock-run (history snapshot)
  (if (endp history)
      snapshot
    (b* (((list pad terminal) (car history)))
      (fq565-board-lock-run (cdr history) (fq565-board-lock-release-step pad terminal snapshot)))))

(defun fq565-modeled-machine-active-history (history snapshot)
  (if (endp history)
      nil
    (b* (((list pad terminal) (car history)))
      (cons (logtail 1 (third snapshot))
            (fq565-modeled-machine-active-history
             (cdr history) (fq565-board-lock-release-step pad terminal snapshot))))))

(defun fq565-observed-machine-active-history (n k outs)
  (if (zp n)
      nil
    (cons (fq565-board-lock-release-pin 'active k outs)
          (fq565-observed-machine-active-history (1- n) (+ 2 k) outs))))

(local
 (defthm fq565-board-lock-release-step-preserves-defined-state
   (implies (and (unsigned-byte-p 1 pad) (fq565-board-lock-release-defined-p snapshot))
            (fq565-board-lock-release-defined-p (fq565-board-lock-release-step pad terminal snapshot)))
   :hints (("Goal" :in-theory (enable fq565-board-lock-release-step fq565-board-lock-release-defined-p
                                     unsigned-byte-p)))))

(local
 (defthm fq565-native-lock-live-clock
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-board-lock-release-at k outs))
        (end (fq565-board-lock-release-at (+ 2 k) outs))
        (pad (fq565-board-lock-pad k envs))
        (terminal (fq565-board-lock-release-pin 'terminal-seen k outs)))
     (implies (and (fq565-board-lock-release-clock 1 k envs outs)
                   (fq565-board-lock-release-defined-p snapshot))
              (and (equal (fq565-board-lock-release-pin 'active k outs) (logtail 1 (third snapshot)))
                   (equal end (fq565-board-lock-release-step pad terminal snapshot)))))
   :hints (("Goal"
            :use ((:instance fq565-g50-model-lock-synchronization-and-activation-follow-the-sampled-lock-and-terminal
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq565-board-lock-release-clock fq565-board-lock-release-at fq565-board-lock-pad
                             fq565-board-lock-release-defined-p fq565-board-lock-release-pin
                             fq468-clock fq468-outputs (:e fq565-board-lock-release-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p logtail lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-native-lock-state-keeps-defined-widths
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-board-lock-release-at k outs))
        (end (fq565-board-lock-release-at (+ 2 k) outs)))
     (implies (and (fq565-board-lock-release-clock 1 k envs outs)
                   (fq565-board-lock-release-defined-p snapshot))
              (fq565-board-lock-release-defined-p end)))
   :hints (("Goal"
            :use (fq565-native-lock-live-clock
                  (:instance fq565-board-lock-release-step-preserves-defined-state
                    (snapshot (fq565-board-lock-release-at k (fq468-outputs envs initst)))
                    (pad (fq565-board-lock-pad k envs))
                    (terminal (fq565-board-lock-release-pin 'terminal-seen k (fq468-outputs envs initst)))))
            :in-theory (e/d (fq565-board-lock-release-clock)
                            ((tau-system) fq468-outputs fq565-board-lock-release-at fq565-board-lock-pad
                             fq565-board-lock-release-defined-p fq565-board-lock-release-pin
                             fq565-board-lock-release-step fq565-board-lock-release-step-preserves-defined-state))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-machine-activation-and-release-state-follow-the-guarded-lock-history
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-board-lock-release-at k outs))
       (history (fq565-board-lock-history n k envs outs))
       (end (fq565-board-lock-release-at (+ k (* 2 n)) outs)))
    (implies (and (natp n) (natp k) (fq565-board-lock-release-window n k envs outs)
                  (fq565-board-lock-release-defined-p snapshot))
             (and (equal (fq565-observed-machine-active-history n k outs)
                         (fq565-modeled-machine-active-history history snapshot))
                  (fq565-board-lock-release-defined-p end)
                  (equal end (fq565-board-lock-run history snapshot)))))
  :hints (("Goal"
           :induct (fq565-board-lock-release-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-board-lock-release-at fq565-board-lock-release-clock
                               fq565-board-lock-release-defined-p fq565-board-lock-release-pin fq565-board-lock-pad
                               fq565-board-lock-release-step logtail)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq565-native-lock-live-clock fq565-native-lock-state-keeps-defined-widths)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-native-lock-reset-clock
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-board-lock-release-at (+ 2 reset) outs)))
     (implies (fq565-board-lock-release-clock 0 reset envs outs)
              (and (equal snapshot '(0 0 0)) (fq565-board-lock-release-defined-p snapshot))))
   :hints (("Goal"
            :use ((:instance fq565-g50-reset-initializes-the-model-lock-synchronizer-and-activation-state
                    (base-cycle reset) (base-cycle+1 (+ 1 reset)) (base-cycle+2 (+ 2 reset))))
            :in-theory (e/d (fq565-board-lock-release-clock fq565-board-lock-release-at fq565-board-lock-pad
                             fq565-board-lock-release-defined-p fq565-board-lock-release-pin
                             fq468-clock fq468-outputs (:e fq565-board-lock-release-ports-fsm-output-map) (:e unsigned-byte-p))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take (:d unsigned-byte-p) lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-board-lock-first-released-sample-is-natural
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

(defthm fq565-g50-machine-activation-history-is-derived-from-reset-lock-and-terminal-contacts
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (history (fq565-board-lock-history n start envs outs))
       (end (fq565-board-lock-release-at (+ start (* 2 n)) outs)))
    (implies (and (natp n) (natp reset) (fq565-board-lock-release-clock 0 reset envs outs)
                  (fq565-board-lock-release-window n start envs outs))
             (and (equal (fq565-observed-machine-active-history n start outs)
                         (fq565-modeled-machine-active-history history '(0 0 0)))
                  (fq565-board-lock-release-defined-p end)
                  (equal end (fq565-board-lock-run history '(0 0 0))))))
  :hints (("Goal"
           :use (fq565-board-lock-first-released-sample-is-natural
                 fq565-native-lock-reset-clock
                 (:instance fq565-g50-machine-activation-and-release-state-follow-the-guarded-lock-history
                   (k (+ 2 reset))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
