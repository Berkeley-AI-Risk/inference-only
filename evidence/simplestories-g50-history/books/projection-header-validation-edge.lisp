(in-package "SV")

(include-book "projection-metadata-reader-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-header-validation-view ()
  (let ((path (concatenate 'string
                "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_group_stream.")))
    `(defsvtv$ fq468-projection-header-validation-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "owner_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "fail_closed_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string path "meta_fail") reader-fault :cond mf-c :output reader-fault-seen)
          (,(concatenate 'string path "upstream_fail_closed_i") upstream :cond up-c :output upstream-seen)
          (,(concatenate 'string path "weight_response_accept") weight-pop :cond w-c :output weight-pop-seen)
          (,(concatenate 'string path "metadata_transfer") emit :cond emit-c :output emit-seen)
          (,(concatenate 'string path "meta_done_transfer") done :cond done-c :output done-seen)
          (,(concatenate 'string path "group_q") group :cond group-c :output group-seen)
          (,(concatenate 'string path "valid_lanes_q") lanes :cond lanes-c :output lanes-seen)
          (,(concatenate 'string path "metadata_count_q") count :cond count-c :output count-seen)
          (,(concatenate 'string path "meta_row_index") row :cond row-c :output row-seen)
          (,(concatenate 'string path "meta_last") last-row :cond last-c :output last-seen)
          (,(concatenate 'string path "meta_multiplier") multiplier :cond mul-c :output multiplier-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string path "reset_n") rise-reset :cond rr-c :output rise-reset-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "reset_n") after-reset :cond ar-c :output after-reset-seen))
         :outputs ((,(concatenate 'string path "state_q") next-phase)
                   (,(concatenate 'string path "metadata_count_q") next-count)
                   (,(concatenate 'string path "fail_closed_q") next-fault)))))))

(fq468-define-projection-header-validation-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-header-validation-data)
 (make-event
  '(def-svtv-refinement fq468-projection-header-validation-ports fq468-projection-header-validation-data
     :svtv-spec fq468-projection-header-validation-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-header-validation-algebra
     :svtv fq468-projection-header-validation-ports :svtv-spec fq468-projection-header-validation-spec
     :input-vars () :spec-override-vars ()
     :override-vars (group lanes count row last-row multiplier)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (phase 2) (owner 1) (clear 0) (fault 0) (reader-fault 0)
                             (upstream 0) (weight-pop 0) (emit 1) (done 0))
     :unsigned-byte-hyps t :output-vars (next-phase next-count next-fault)
     :concl (let ((matches (and (< count lanes)
                                (equal row (+ (* 64 group) count))
                                (equal last-row (if (equal (+ 1 count) lanes) 1 0))
                                (< 0 multiplier) (< multiplier 32768))))
              (and (equal next-phase (if matches 2 7))
                   (equal next-count (if matches (+ 1 count) count))
                   (equal next-fault (if matches 0 1))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-header-validates-the-emitted-row-before-advancing
     :svtv-spec-thmname fq468-projection-header-validation-algebra :eliminate-override-vars :all
     :rule-classes nil)))

(defthm fq468-g50-header-validation-uses-the-readers-physical-record-pins
  (let ((header (fq468-projection-header-validation-ports-fsm-output-map))
        (reader (fq468-projection-metadata-reader-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'row-seen header)) (cadr (hons-get 'metadata-row reader)))
         (equal (cadr (hons-get 'last-seen header)) (cadr (hons-get 'metadata-last reader)))
         (equal (cadr (hons-get 'multiplier-seen header)) (cadr (hons-get 'metadata-multiplier reader)))
         (equal (cadr (hons-get 'count-seen header)) (cadr (hons-get 'next-count header)))
         (equal (cadr (hons-get 'fault-seen header)) (cadr (hons-get 'next-fault header)))))
  :hints (("Goal" :in-theory (enable fq468-projection-header-validation-ports-fsm-output-map
                                    fq468-projection-metadata-reader-edge-fsm-output-map)))
  :rule-classes nil)
