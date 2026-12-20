(in-package "SV")

(include-book "terminal-final-rms-gamma-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-final-rms-gamma-retention ()
  (let ((rom "u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_norm_rom."))
    `(defsvtv$ fq468-final-rms-gamma-retention :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string rom "read_i") read :cond read-c :output read-seen)
          (,(concatenate 'string rom "coefficient_o") coefficient :cond coeff-c :output coefficient-seen)
          (,(concatenate 'string rom "multiplier_o") multiplier :cond mul-c :output multiplier-seen)
          (,(concatenate 'string rom "tensor_exponent_o") exponent :cond exp-c :output exponent-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs
         ((,(concatenate 'string rom "coefficient_o") next-coefficient)
          (,(concatenate 'string rom "multiplier_o") next-multiplier)
          (,(concatenate 'string rom "tensor_exponent_o") next-exponent)))))))

(fq468-define-final-rms-gamma-retention)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-gamma-retention-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-gamma-retention fq468-final-rms-gamma-retention-data
     :svtv-spec fq468-final-rms-gamma-retention-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-gamma-hold-algebra
     :svtv fq468-final-rms-gamma-retention :svtv-spec fq468-final-rms-gamma-retention-spec
     :input-vars () :spec-override-vars () :override-vars (coefficient multiplier exponent)
     :override-var-bindings ((read 0)) :unsigned-byte-hyps t
     :output-vars (next-coefficient next-multiplier next-exponent)
     :concl (and (equal next-coefficient coefficient) (equal next-multiplier multiplier)
                 (equal next-exponent exponent))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-gamma-registers-hold-without-a-read
     :svtv-spec-thmname fq468-final-rms-gamma-hold-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-g50-final-rms-gamma-fields (k outs)
  (list (fq468-g50-final-rms-gamma-pin 'coefficient k outs)
        (fq468-g50-final-rms-gamma-pin 'multiplier k outs)
        (fq468-g50-final-rms-gamma-pin 'exponent k outs)))

(defund fq468-final-rms-gamma-retention-pin (key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-final-rms-gamma-retention-fsm-output-map))) (nth k outs)))

(defund fq468-g50-final-rms-gamma-no-read (k envs outs)
  (and (fq468-clock (fq468-final-rms-gamma-retention-fsm-constraints) k envs outs)
       (equal (fq468-final-rms-gamma-retention-pin 'read-seen k outs) 0)))

(defun fq468-g50-final-rms-gamma-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-final-rms-gamma-no-read k envs outs)
         (fq468-g50-final-rms-gamma-hold-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-final-rms-gamma-hold-shares-the-read-observations
   (equal (fq468-g50-final-rms-gamma-fields k outs)
          (list (fq468-final-rms-gamma-retention-pin 'coefficient-seen k outs)
                (fq468-final-rms-gamma-retention-pin 'multiplier-seen k outs)
                (fq468-final-rms-gamma-retention-pin 'exponent-seen k outs)))
   :hints (("Goal" :in-theory (enable fq468-g50-final-rms-gamma-fields
                                      fq468-g50-final-rms-gamma-pin fq468-final-rms-gamma-retention-pin)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-gamma-one-qualified-clock-retains-all-fields
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-g50-final-rms-gamma-no-read k envs outs)
                   (equal (fq468-g50-final-rms-gamma-fields k outs) (list coefficient multiplier exponent))
                   (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 multiplier) (unsigned-byte-p 8 exponent))
              (equal (fq468-g50-final-rms-gamma-fields (+ 2 k) outs) (list coefficient multiplier exponent))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-gamma-registers-hold-without-a-read
                             (base-cycle k) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-final-rms-gamma-hold-shares-the-read-observations
                             (outs (fq468-outputs envs initst)))
                  (:instance fq468-final-rms-gamma-hold-shares-the-read-observations
                             (k (+ 2 k)) (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq468-outputs fq468-g50-final-rms-gamma-no-read fq468-clock
                             fq468-g50-final-rms-gamma-fields fq468-g50-final-rms-gamma-pin
                             fq468-final-rms-gamma-retention-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-gamma-stays-resident-through-a-finite-no-read-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 multiplier) (unsigned-byte-p 8 exponent)
                  (equal (fq468-g50-final-rms-gamma-fields k outs) (list coefficient multiplier exponent))
                  (fq468-g50-final-rms-gamma-hold-window n k envs outs))
             (equal (fq468-g50-final-rms-gamma-fields (+ k (* 2 n)) outs)
                    (list coefficient multiplier exponent))))
  :hints (("Goal"
           :induct (fq468-g50-final-rms-gamma-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs
                               fq468-g50-final-rms-gamma-fields fq468-g50-final-rms-gamma-no-read)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-final-rms-gamma-one-qualified-clock-retains-all-fields :do-not-induct t))
  :rule-classes nil)
