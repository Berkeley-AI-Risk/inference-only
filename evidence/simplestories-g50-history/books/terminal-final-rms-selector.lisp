(in-package "SV")

(include-book "terminal-final-rms-gamma-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-final-rms-selector ()
  (let ((rms "u_machine.u_machine.u_token_shell.u_final_rmsnorm."))
    `(defsvtv$ fq468-final-rms-selector-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string rms "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string rms "selector_q") selector :cond selector-c :output selector-seen)
          (,(concatenate 'string rms "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string rms "clear_i") clear :cond clear-c :output clear-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string rms "rst_n") rise-reset :cond rr-c :output rr-seen)
                     (,(concatenate 'string rms "clear_i") rise-clear :cond rc-c :output rc-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string rms "rst_n") after-reset :cond ar-c :output ar-seen))
         :outputs ((,(concatenate 'string rms "selector_q") next-selector)))))))

(fq468-define-final-rms-selector)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-selector-edge-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-selector-edge fq468-final-rms-selector-edge-data
     :svtv-spec fq468-final-rms-selector-edge-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-active-selector-algebra
     :svtv fq468-final-rms-selector-edge :svtv-spec fq468-final-rms-selector-edge-spec
     :input-vars () :spec-override-vars () :override-vars (phase selector)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0))
     :unsigned-byte-hyps t :output-vars (next-selector)
     :hyp (not (equal phase 0))
     :concl (equal next-selector selector)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-active-service-keeps-the-physical-selector
     :svtv-spec-thmname fq468-final-rms-active-selector-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-final-rms-selector-pin (key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-final-rms-selector-edge-fsm-output-map))) (nth k outs)))

(defund fq468-g50-final-rms-selector-clock (k envs outs)
  (let ((phase (fq468-final-rms-selector-pin 'phase-seen k outs)))
    (and (fq468-clock (fq468-final-rms-selector-edge-fsm-constraints) k envs outs)
         (equal (fq468-final-rms-selector-pin 'reset-seen k outs) 1)
         (equal (fq468-final-rms-selector-pin 'rr-seen (+ 1 k) outs) 1)
         (equal (fq468-final-rms-selector-pin 'ar-seen (+ 2 k) outs) 1)
         (equal (fq468-final-rms-selector-pin 'clear-seen k outs) 0)
         (equal (fq468-final-rms-selector-pin 'rc-seen (+ 1 k) outs) 0)
         (unsigned-byte-p 5 phase) (not (equal phase 0)))))

(defun fq468-g50-final-rms-selector-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-final-rms-selector-clock k envs outs)
         (fq468-g50-final-rms-selector-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-final-rms-selector-views-observe-the-same-register
   (and (equal (fq468-final-rms-selector-pin 'selector-seen k outs)
               (fq468-g50-final-rms-ingress-pin 'sel-seen k outs))
        (equal (fq468-final-rms-selector-pin 'next-selector k outs)
               (fq468-g50-final-rms-ingress-pin 'sel-seen k outs)))
   :hints (("Goal" :in-theory (enable fq468-final-rms-selector-pin fq468-g50-final-rms-ingress-pin)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-selector-survives-one-active-clock
  (let* ((outs (fq468-outputs envs initst))
         (selector (fq468-g50-final-rms-ingress-pin 'sel-seen k outs)))
    (implies (and (fq468-g50-final-rms-selector-clock k envs outs) (unsigned-byte-p 4 selector))
             (equal (fq468-g50-final-rms-ingress-pin 'sel-seen (+ 2 k) outs) selector)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-active-service-keeps-the-physical-selector
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-final-rms-selector-views-observe-the-same-register
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-selector-views-observe-the-same-register
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-g50-final-rms-selector-clock
                            fq468-final-rms-selector-pin fq468-g50-final-rms-ingress-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-selector-survives-an-active-window
  (let* ((outs (fq468-outputs envs initst))
         (selector (fq468-g50-final-rms-ingress-pin 'sel-seen k outs)))
    (implies (and (natp n) (natp k) (unsigned-byte-p 4 selector)
                  (fq468-g50-final-rms-selector-window n k envs outs))
             (equal (fq468-g50-final-rms-ingress-pin 'sel-seen (+ k (* 2 n)) outs) selector)))
  :hints (("Goal"
           :induct (fq468-g50-final-rms-selector-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs fq468-g50-final-rms-selector-clock
                               fq468-g50-final-rms-ingress-pin unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-final-rms-selector-survives-one-active-clock :do-not-induct t))
  :rule-classes nil)
