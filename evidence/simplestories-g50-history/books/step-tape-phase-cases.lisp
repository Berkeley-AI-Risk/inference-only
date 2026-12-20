(in-package "SV")

(include-book "shell-busy-tape-invariant" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-prefix-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))

; These are cutpoints for the shell's next-state logic. They are sampled
; from the original board by the lifted theorem. No transfer has to fire.
(defconst *fq661-step-phase-contacts*
  '(("state_q" phase phase-c phase-seen next-phase 5)
    ("fail_q" fail fail-c fail-seen next-fail 1)
    ("upstream_fault_i" upstream upstream-c upstream-seen nil 1)
    ("child_fault" child child-c child-seen nil 1)
    ("lock_fault" lock-fault lock-fault-c lock-fault-seen nil 1)
    ("watchdog_fault" watchdog watchdog-c watchdog-seen nil 1)
    ("public_protocol_fault" public-fault public-fault-c public-fault-seen nil 1)
    ("private_protocol_fault" private-fault private-fault-c private-fault-seen nil 1)
    ("embed_start_valid" embed-start-valid embed-start-valid-c embed-start-valid-seen nil 1)
    ("embed_start_ready" embed-start-ready embed-start-ready-c embed-start-ready-seen nil 1)
    ("embed_result_valid" embed-valid embed-valid-c embed-valid-seen nil 1)
    ("embed_result_index" embed-index embed-index-c embed-index-seen nil 8 embed-result)
    ("embed_result_last" embed-last embed-last-c embed-last-seen nil 1 embed-result)
    ("embed_result_mantissa" embed-data embed-data-c embed-data-seen nil 16 embed-result)
    ("embed_result_exponent" embed-exp embed-exp-c embed-exp-seen nil 8 embed-result)
    ("embedding_exponent_q" saved-embed-exp saved-embed-exp-c saved-embed-exp-seen nil 8 embed-result)
    ("embed_result_transfer" embed-result embed-result-c embed-result-seen nil 1)
    ("embed_done_transfer" embed-done embed-done-c embed-done-seen nil 1)
    ("layer_start_transfer" layer-start layer-start-c layer-start-seen nil 1)
    ("layer_input_transfer" layer-input layer-input-c layer-input-seen nil 1)
    ("embedding_read_q" layer-input-data layer-input-data-c layer-input-data-seen nil 16 layer-input)
    ("private_layer_result_valid_i" layer-valid layer-valid-c layer-valid-seen nil 1)
    ("private_layer_result_index_i" layer-index layer-index-c layer-index-seen nil 8 layer-result)
    ("private_layer_result_last_i" layer-last layer-last-c layer-last-seen nil 1 layer-result)
    ("private_layer_result_mantissa_i" layer-data layer-data-c layer-data-seen nil 16 layer-result)
    ("private_layer_result_exponent_i" layer-exp layer-exp-c layer-exp-seen nil 8 layer-result)
    ("layer5_exponent_q" saved-layer-exp saved-layer-exp-c saved-layer-exp-seen nil 8 layer-result)
    ("layer_result_transfer" layer-result layer-result-c layer-result-seen nil 1)
    ("layer_done_transfer" layer-done layer-done-c layer-done-seen nil 1)
    ("private_layer_busy_i" layer-busy layer-busy-c layer-busy-seen nil 1)
    ("next_prefixes_match" next-match next-match-c next-match-seen nil 1)
    ("replay_position_q" position position-c position-seen nil 12)
    ("tape_count_q" tape tape-c tape-seen nil 12)
    ("last_hidden_valid_q" hidden hidden-c hidden-seen nil 1)
    ("capture_index_q" capture capture-c capture-seen nil 8)
    ("stream_index_q" stream stream-c stream-seen nil 8)
    ("rms_start_valid" rms-start-valid rms-start-valid-c rms-start-valid-seen nil 1)
    ("rms_start_ready" rms-start-ready rms-start-ready-c rms-start-ready-seen nil 1)
    ("rms_input_valid" rms-input-valid rms-input-valid-c rms-input-valid-seen nil 1)
    ("rms_input_ready" rms-input-ready rms-input-ready-c rms-input-ready-seen nil 1)
    ("layer5_read_q" rms-input-data rms-input-data-c rms-input-data-seen nil 16 rms-input)
    ("rms_result_valid" rms-valid rms-valid-c rms-valid-seen nil 1)
    ("rms_result_index" rms-index rms-index-c rms-index-seen nil 8 rms-result)
    ("rms_result_last" rms-last rms-last-c rms-last-seen nil 1 rms-result)
    ("rms_result_mantissa" rms-data rms-data-c rms-data-seen nil 16 rms-result)
    ("rms_result_exponent" rms-exp rms-exp-c rms-exp-seen nil 8 rms-result)
    ("final_norm_exponent_q" saved-rms-exp saved-rms-exp-c saved-rms-exp-seen nil 8 rms-result)
    ("rms_result_transfer" rms-result rms-result-c rms-result-seen nil 1)
    ("rms_done_transfer" rms-done rms-done-c rms-done-seen nil 1)
    ("private_head_start_valid_o" head-start-valid head-start-valid-c head-start-valid-seen nil 1)
    ("private_head_start_ready_i" head-start-ready head-start-ready-c head-start-ready-seen nil 1)
    ("argmax_start_valid" argmax-start-valid argmax-start-valid-c argmax-start-valid-seen nil 1)
    ("argmax_start_ready" argmax-start-ready argmax-start-ready-c argmax-start-ready-seen nil 1)
    ("private_head_activation_valid_o" head-input-valid head-input-valid-c head-input-valid-seen nil 1)
    ("private_head_activation_ready_i" head-input-ready head-input-ready-c head-input-ready-seen nil 1)
    ("final_norm_read_q" head-input-data head-input-data-c head-input-data-seen nil 16 head-input)
    ("head_done_transfer" head-done head-done-c head-done-seen nil 1)
    ("head_last_transfer" head-last head-last-c head-last-seen nil 1)))

(defun fq661-step-phase-port-fields (contacts)
  (if (endp contacts)
      nil
    (cons (take 5 (car contacts)) (fq661-step-phase-port-fields (cdr contacts)))))

(defmacro fq661-define-step-phase-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (contacts *fq661-step-phase-contacts*))
    `(defsvtv$ fq661-step-phase-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path (fq661-step-phase-port-fields contacts) nil)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path (take 2 (fq661-step-phase-port-fields contacts)) t))))))

(fq661-define-step-phase-ports)

(defund fq661-step-busy-phase-p (phase)
  (and (integerp phase) (<= 1 phase) (<= phase 20)))

(defconst *fq661-step-data-conditions*
  '((embed-result (and (equal phase 3) (equal embed-valid 1)))
    (layer-input (and (equal phase 7) (equal layer-input 1)))
    (layer-result (and (equal phase 8) (equal layer-valid 1)))
    (rms-input (and (equal phase 13) (equal rms-input-valid 1) (equal rms-input-ready 1)))
    (rms-result (and (equal phase 14) (equal rms-valid 1)))
    (head-input (and (equal phase 19) (equal head-input-valid 1) (equal head-input-ready 1)))))

(defun fq661-step-data-hyp (case)
  (if (eq case 'otherwise)
      (list 'not (cons 'or (strip-cadrs *fq661-step-data-conditions*)))
    (cadr (assoc-eq case *fq661-step-data-conditions*))))

(defun fq661-step-case-inputs (case contacts)
  (if (endp contacts)
      nil
    (let* ((entry (car contacts))
           (group (nth 6 entry))
           (active (or (not group) (eq group case))))
      (if active
          (cons (cadr entry) (fq661-step-case-inputs case (cdr contacts)))
        (fq661-step-case-inputs case (cdr contacts))))))

(defun fq661-step-phase-rule (case)
  (acl2::packn-pos (list 'fq661-shell-busy-phase- case) 'fq661-step-busy-phase-p))

(defun fq661-step-phase-lift (case)
  (acl2::packn-pos (list 'fq661-g50-shell-busy-phase- case) 'fq661-step-busy-phase-p))

(defun fq661-step-phase-cases ()
  (append (strip-cars *fq661-step-data-conditions*) '(otherwise)))

(defun fq661-phase-case-events (cases)
  (if (endp cases)
      nil
    (let* ((case (car cases))
           (contacts *fq661-step-phase-contacts*)
           (event (fq661-step-phase-rule case)))
      (list*
       `(def-svtv-generalized-thm ,event
          :svtv fq661-step-phase-ports :svtv-spec fq661-step-phase-spec
          :input-vars () :spec-override-vars ()
          :override-vars ,(fq661-step-case-inputs case contacts)
          :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                                  (clear-low 0) (clear-rise 0))
          :unsigned-byte-hyps t :output-vars (next-phase next-fail)
          :hyp (and (fq661-step-busy-phase-p phase) ,(fq661-step-data-hyp case))
          :concl (or (and (equal next-fail 1) (equal next-phase 31))
                     (and (equal next-fail 0)
                          (or (fq661-step-busy-phase-p next-phase)
                              (and (equal phase 20) (equal next-phase 21)))))
          :lemma-args (:rule-classes nil) :rule-classes nil)
       `(def-svtv-to-fsm-thm ,(fq661-step-phase-lift case)
          :svtv-spec-thmname ,event :eliminate-override-vars :all :rule-classes nil)
       (fq661-phase-case-events (cdr cases))))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrite fq661-step-busy-phase-p))
 (def-svtv-data-export fq661-step-phase-data)
 (make-event
  '(def-svtv-refinement fq661-step-phase-ports fq661-step-phase-data
     :svtv-spec fq661-step-phase-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event (cons 'progn (fq661-phase-case-events (fq661-step-phase-cases)))))

(defund fq661-step-phase-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq661-step-phase-ports-fsm-output-map))) (nth k outs)))

(defun fq661-binary-contact-bindings (contacts)
  (if (endp contacts)
      nil
    (let ((entry (car contacts)))
      (cons (list (cadr entry)
                  (list 'fq661-step-phase-pin (list 'quote (nth 3 entry)) 'k 'outs))
            (fq661-binary-contact-bindings (cdr contacts))))))

(defun fq661-contact-width-clauses (contacts)
  (if (endp contacts)
      nil
    (let* ((entry (car contacts))
           (group (nth 6 entry))
           (width (list 'unsigned-byte-p (nth 5 entry) (cadr entry))))
      (cons (if group (list 'implies (fq661-step-data-hyp group) width) width)
            (fq661-contact-width-clauses (cdr contacts))))))

(defmacro fq661-define-step-binary-contacts ()
  `(defund fq661-step-binary-contacts-p (k outs)
     (let ,(fq661-binary-contact-bindings *fq661-step-phase-contacts*)
       (and ,@(fq661-contact-width-clauses *fq661-step-phase-contacts*)))))

(fq661-define-step-binary-contacts)

(defund fq661-step-released-p (k outs)
  (and (equal (fq661-step-phase-pin 'reset-low-seen k outs) 1)
       (equal (fq661-step-phase-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq661-step-phase-pin 'reset-after-seen (+ 2 k) outs) 1)))

(defund fq661-step-clear-low-p (k outs)
  (and (equal (fq661-step-phase-pin 'clear-low-seen k outs) 0)
       (equal (fq661-step-phase-pin 'clear-rise-seen (+ 1 k) outs) 0)))

(defund fq661-step-phase-clock-p (k envs outs)
  (and (fq468-clock (fq661-step-phase-ports-fsm-constraints) k envs outs)
       (fq661-step-binary-contacts-p k outs)))

(defthm fq661-step-phase-probes-name-the-same-state
  (and (equal (fq661-step-phase-pin 'phase-seen k outs)
              (fq661-step-phase-pin 'next-phase k outs))
       (equal (fq661-step-phase-pin 'fail-seen k outs)
              (fq661-step-phase-pin 'next-fail k outs))
       (equal (fq661-step-phase-pin 'phase-seen k outs)
              (fq468-shell-tape-count-pin 'phase-seen k outs))
       (equal (fq661-step-phase-pin 'phase-seen k outs)
              (fq468-shell-prefix-pin 'next-phase k outs)))
  :hints (("Goal" :in-theory
           (e/d (fq661-step-phase-pin fq468-shell-tape-count-pin fq468-shell-prefix-pin
                 (:e fq661-step-phase-ports-fsm-output-map)
                 (:e fq468-shell-tape-count-ports-fsm-output-map)
                 (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil)
