(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-layer-sequence-ingress-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_sequence.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (inputs '(("start_valid_i" start start-c start-seen nil)
                   ("fixed_position_i" supplied-pos supplied-pos-c supplied-pos-seen nil)
                   ("input_exponent_i" exponent exponent-c exponent-seen nil)
                   ("prefixes_match" matching matching-c matching-seen nil)
                   ("model_lock_i" locked locked-c locked-seen nil)
                   ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                   ("protocol_fault" protocol protocol-c protocol-seen nil)
                   ("input_valid_i" valid valid-c valid-seen nil)
                   ("input_index_i" index index-c index-seen nil)
                   ("input_last_i" last last-c last-seen nil)
                   ("input_mantissa_i" word word-c word-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("fault_q" fault fault-c fault-seen next-fault)
                      ("position_q" position position-c position-seen next-position)
                      ("layer_q" layer layer-c layer-seen next-layer)
                      ("stage_q" stage stage-c stage-seen next-stage)
                      ("stream_index_q" row row-c row-seen next-row)
                      ("input_exponent_q" saved-exp saved-exp-c saved-exp-seen next-exp))))
    `(defsvtv$ fq468-layer-sequence-ingress-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path inputs nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "start_ready_o") start-ready)
                   (,(concatenate 'string path "input_ready_o") input-ready)
                   (,(concatenate 'string path "private_ingress_write_o") written)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-layer-sequence-ingress-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-layer-sequence-ingress-data)
 (make-event
  '(def-svtv-refinement fq468-layer-sequence-ingress-ports fq468-layer-sequence-ingress-data
     :svtv-spec fq468-layer-sequence-ingress-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-layer-sequence-position-admission-algebra
     :svtv fq468-layer-sequence-ingress-ports :svtv-spec fq468-layer-sequence-ingress-spec
     :input-vars () :spec-override-vars () :override-vars (supplied-pos exponent matching)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (phase 0) (fault 0) (locked 1)
                             (upstream 0) (protocol 0) (start 1))
     :unsigned-byte-hyps t
     :hyp (and (equal matching 1) (signed-byte-p 6 (logext 8 exponent)))
     :output-vars (start-ready next-phase next-fault next-position next-layer next-stage next-row next-exp)
     :concl (and (equal start-ready 1) (equal next-phase 1) (equal next-fault 0)
                 (equal next-position supplied-pos) (equal next-layer 0) (equal next-stage 0)
                 (equal next-row 0) (equal next-exp exponent))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-semantic-position-admission-installs-the-layer-zero-ingress-owner
     :svtv-spec-thmname fq468-layer-sequence-position-admission-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-layer-sequence-position-rejection-algebra
     :svtv fq468-layer-sequence-ingress-ports :svtv-spec fq468-layer-sequence-ingress-spec
     :input-vars () :spec-override-vars () :override-vars (exponent matching)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (phase 0) (fault 0) (locked 1)
                             (upstream 0) (protocol 0) (start 1))
     :unsigned-byte-hyps t
     :hyp (or (equal matching 0) (not (signed-byte-p 6 (logext 8 exponent))))
     :output-vars (next-phase next-fault)
     :concl (and (equal next-phase 7) (equal next-fault 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-semantic-position-admission-faults-on-prefix-or-exponent-mismatch
     :svtv-spec-thmname fq468-layer-sequence-position-rejection-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-layer-sequence-ingress-row-algebra
     :svtv fq468-layer-sequence-ingress-ports :svtv-spec fq468-layer-sequence-ingress-spec
     :input-vars () :spec-override-vars () :override-vars (valid index last word row position saved-exp)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (phase 1) (fault 0) (protocol 0)
                             (layer 0) (stage 0))
     :unsigned-byte-hyps t
     :output-vars (input-ready written next-phase next-fault next-row next-position next-layer next-stage next-exp)
     :concl (let* ((offered (equal valid 1))
                   (legal (and (equal index row) (equal last (if (equal row 255) 1 0))
                               (not (equal word 32768))))
                   (take (and offered legal))
                   (bad (and offered (not legal)))
                   (complete (and take (equal row 255))))
              (and (equal input-ready 1) (equal written (if take 1 0))
                   (equal next-phase (cond (bad 7) (complete 2) (t 1)))
                   (equal next-fault (if bad 1 0))
                   (equal next-row (cond (complete 0) (take (+ 1 row)) (t row)))
                   (equal next-position position) (equal next-layer 0) (equal next-stage 0)
                   (equal next-exp saved-exp)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-semantic-ingress-advances-only-on-an-ordered-row
     :svtv-spec-thmname fq468-layer-sequence-ingress-row-algebra
     :eliminate-override-vars :all :rule-classes nil)))
