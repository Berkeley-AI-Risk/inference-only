(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-fold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-compare ()
  (let ((p "u_machine.u_machine.u_token_shell.u_exact_argmax."))
    `(defsvtv$ fq468-head-compare :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "pending_scaled_q") left :cond lv-c :output lv-seen)
          (,(concatenate 'string p "pending_exponent_q") lexp :cond lx-c :output lx-seen)
          (,(concatenate 'string p "best_scaled_q") right :cond rv-c :output rv-seen)
          (,(concatenate 'string p "best_exponent_q") rexp :cond rx-c :output rx-seen)
          (,(concatenate 'string p "best_valid_q") valid :cond valid-c :output valid-seen))
         :outputs
         ((,(concatenate 'string p "exact_row_greater") greater)
          (,(concatenate 'string p "row_better") better)))))))

(fq468-define-head-compare)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-compare-data)
 (make-event
  '(def-svtv-refinement fq468-head-compare fq468-head-compare-data
     :svtv-spec fq468-head-compare-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-head-compare-algebra
     :svtv fq468-head-compare :svtv-spec fq468-head-compare-spec
     :input-vars () :spec-override-vars () :override-vars (left lexp right rexp valid)
     :unsigned-byte-hyps t :output-vars (greater better)
     :enable (hc-raw-greater)
     :concl (let ((strict (hc-raw-greater left lexp right rexp)))
              (and (equal greater (if strict 1 0))
                   (equal better (if (or (equal valid 0) strict) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-compares-the-owned-signed-logits-exactly
     :svtv-spec-thmname fq468-head-compare-algebra
     :eliminate-override-vars :all :rule-classes nil)))
