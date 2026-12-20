(in-package "SV")

(include-book "g50-reset-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The gain controller selects the indexed gamma entry and later offers the
; retained signed product on the actual final-normalizer input port.
(defsvtv$ fq468-final-rms-raw-input :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :overrides
   (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q"
     service-state :cond service-state-test :output service-state-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.interface_live"
     service-live :cond service-live-test :output service-live-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.lane_index_q"
     lane :cond lane-test :output lane-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.selector_q"
     selector :cond selector-test :output selector-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.raw_q"
     raw :cond raw-test :output raw-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.raw_source_exponent_q"
     exponent :cond exponent-test :output exponent-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_valid_i" input-valid)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_row_index_i" input-row)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_raw_i" input-raw)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_source_exponent_i" input-exponent)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_last_i" input-last)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_norm_rom.fixed_address_i" gamma-address)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_norm_rom.read_i" gamma-read)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-raw-input-data)
 (make-event '(def-svtv-refinement fq468-final-rms-raw-input fq468-final-rms-raw-input-data
              :svtv-spec fq468-final-rms-raw-input-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-final-rms-raw-input-algebra
     :svtv fq468-final-rms-raw-input :svtv-spec fq468-final-rms-raw-input-spec
     :input-vars () :spec-override-vars ()
     :override-vars (service-state service-live lane)
     :unsigned-byte-hyps t :output-vars (input-valid input-row input-last)
     :hyp t
     :concl (and (equal input-valid (if (and (equal service-live 1) (equal service-state 13)) 1 0))
                 (equal input-row lane)
                 (equal input-last (if (equal lane 255) 1 0)))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-final-normalizer-offer-is-indexed-by-the-rms-controller
     :svtv-spec-thmname fq468-final-rms-raw-input-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fq468-final-rms-raw-gamma-address-algebra
     :svtv fq468-final-rms-raw-input :svtv-spec fq468-final-rms-raw-input-spec
     :input-vars () :spec-override-vars () :override-vars (service-state lane selector)
     :unsigned-byte-hyps t :output-vars (gamma-address gamma-read)
     :hyp t
     :concl (and (equal gamma-address (logapp 8 lane selector))
                 (equal gamma-read (if (equal service-state 8) 1 0)))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-final-gamma-rom-reads-the-address-selected-by-rms
     :svtv-spec-thmname fq468-final-rms-raw-gamma-address-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-final-rms-raw-input-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-final-rms-raw-input-fsm-output-map)))
               (nth k outs)))

(defthm fq468-g50-final-normalizer-input-data-is-the-rms-controllers-raw-record
  (and (equal (fq468-final-rms-raw-input-pin 'input-raw k outs)
              (fq468-final-rms-raw-input-pin 'raw-seen k outs))
       (equal (fq468-final-rms-raw-input-pin 'input-exponent k outs)
              (fq468-final-rms-raw-input-pin 'exponent-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-final-rms-raw-input-pin)))
  :rule-classes nil)
