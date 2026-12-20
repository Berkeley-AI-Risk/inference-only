(in-package "SV")

(include-book "embedding-auth-bank-lifetime" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-bank-successful-phase-clock (phase-map control-map constraints k envs outs)
  (let* ((phase (fq468-auth-bank-pin phase-map 'phase-seen k outs))
         (count (fq468-auth-bank-pin control-map 'count-seen k outs))
         (limit (fq468-auth-bank-pin control-map 'limit-seen k outs))
         (take (fq468-auth-bank-pin control-map 'fill-seen k outs)))
    (and (fq468-clock constraints k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (posp phase) (<= phase 9)
         (equal (fq468-auth-bank-pin control-map 'phase-seen k outs) phase)
         (equal (fq468-auth-bank-pin control-map 'begin-seen k outs) 0)
         (equal (fq468-auth-bank-pin control-map 'fault-seen k outs) 0)
         (equal (fq468-auth-bank-pin control-map 'protocol-seen k outs) 0)
         (equal (fq468-auth-bank-pin control-map 'digest-error-seen k outs) 0)
         (unsigned-byte-p 8 count) (unsigned-byte-p 8 limit)
         (unsigned-byte-p 7 (fq468-auth-bank-pin control-map 'block-seen k outs))
         (unsigned-byte-p 1 (fq468-auth-bank-pin control-map 'hash-done-seen k outs))
         (unsigned-byte-p 1 take)
         (implies (equal phase 1)
                  (and (posp limit)
                       (fq468-ddr-fill-clock k envs outs)
                       (equal count (fq468-ddr-fill-pin 'received-seen k outs))
                       (equal limit (fq468-ddr-fill-pin 'size-seen k outs))
                       (equal take (fq468-ddr-fill-pin 'receive-seen k outs)))))))

(defun fq468-bank-successful-phase-window (n phase-map control-map constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-bank-successful-phase-clock phase-map control-map constraints k envs outs)
         (fq468-bank-successful-phase-window (1- n) phase-map control-map constraints (+ 2 k) envs outs))))

(local (defthm fq468-bank-phase-clock-indices
    (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defmacro fq468-prove-bank-successful-phase-clock (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-PHASE-CONTROL-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-PHASE-CONTROL-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-PHASE-CONTROL-SPEC-" suffix) 'fq468))
         (control (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-PHASE-CONTROL-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-PHASE-CONTROL-" suffix "-FSM-CONSTRAINTS") 'fq468))
         (phase-map (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATION-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SUCCESSFUL-PHASE-ALGEBRA-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-LEAVES-FILL-ON-ITS-LAST-RETURN-AND-REACHES-READY-THROUGH-COMPARE-" suffix) 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string "FQ468-BANK-PHASE-CONTROL-USES-THE-ALLOCATION-PHASE-" suffix) 'fq468))
         (step (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-PHASE-CLOCK-CONTROLS-ITS-FILL-AND-VERIFICATION-BOUNDARIES-" suffix) 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-PHASE-WINDOW-SUPPLIES-ITS-LIFETIME-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
          :overrides
          ((,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "begin_fire") begin :cond begin-test :output begin-seen)
           (,(concatenate 'string path "fault_o") fault :cond fault-test :output fault-seen)
           (,(concatenate 'string path "protocol_error") protocol :cond protocol-test :output protocol-seen)
           (,(concatenate 'string path "digest_error") digest-error :cond digest-error-test :output digest-error-seen)
           (,(concatenate 'string path "fill_count_q") count :cond count-test :output count-seen)
           (,(concatenate 'string path "valid_words_q") limit :cond limit-test :output limit-seen)
           (,(concatenate 'string path "fill_fire") take-word :cond fill-test :output fill-seen)
           (,(concatenate 'string path "block_q") block-index :cond block-test :output block-seen)
           (,(concatenate 'string path "sha_done") hash-done :cond hash-done-test :output hash-done-seen)))
         (:label rise :inputs (("core_clk_i" 1)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs ((,(concatenate 'string path "state_q") next-phase)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data :svtv-spec ,spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (phase count limit take-word block-index hash-done)
          :override-var-bindings ((begin 0) (fault 0) (protocol 0) (digest-error 0))
          :unsigned-byte-hyps t :output-vars (next-phase)
          :hyp (and (< 0 phase) (<= phase 9) (implies (equal phase 1) (< 0 limit)))
          :concl
          (if (equal phase 1)
              (equal next-phase (if (and (equal take-word 1) (equal (+ 1 count) limit)) (if (equal limit 128) 3 2) 1))
            (and (unsigned-byte-p 4 next-phase) (<= 2 next-phase) (<= next-phase 9)
                 (equal (equal next-phase 9) (or (equal phase 8) (equal phase 9)))))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil))
       (local (defthm ,alias
         (equal (cadr (hons-get 'next-phase (,control))) (cadr (hons-get 'phase-seen (,phase-map))))
         :hints (("Goal" :in-theory (enable ,control ,phase-map)))
         :rule-classes nil))
       (defthm ,step
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-bank-successful-phase-clock (,phase-map) (,control) (,constraints) k envs outs)
                    (fq468-bank-lifetime-control-step (,phase-map) k outs)))
         :hints (("Goal"
                  :use (,alias fq468-bank-phase-clock-indices
                        (:instance ,edge (base-cycle k) (base-cycle+2 (+ 2 k)))
                        fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns)
                  :in-theory (e/d (fq468-bank-successful-phase-clock fq468-bank-lifetime-control-step
                                   fq468-auth-bank-pin fq468-clock fq468-outputs ,control ,phase-map unsigned-byte-p integer-range-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fq468-ddr-fill-clock
                                   fq468-ddr-fill-pin fq468-ddr-transfer-pin lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,history
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-bank-successful-phase-window n (,phase-map) (,control) (,constraints) k envs outs)
                    (fq468-bank-phase-history n (,phase-map) k outs)))
         :hints (("Goal"
                  :induct (fq468-bank-successful-phase-window n (,phase-map) (,control) (,constraints) k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-bank-successful-phase-window fq468-bank-phase-history)
                                  (fq468-outputs fq468-bank-successful-phase-clock fq468-bank-lifetime-control-step
                                   ,phase-map ,control ,constraints))
                  :do-not '(generalize eliminate-destructors))
                 ("Subgoal *1/2" :use ,step :do-not-induct t))
         :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-successful-phase-clock 0)
 (fq468-prove-bank-successful-phase-clock 1)
 (fq468-prove-bank-successful-phase-clock 2)
 (fq468-prove-bank-successful-phase-clock 3))
