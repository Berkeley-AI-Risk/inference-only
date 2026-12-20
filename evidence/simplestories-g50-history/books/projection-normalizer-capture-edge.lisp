(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-normalizer-capture-ports ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.")
         (reset (concatenate 'string p "rst_n")))
    `(defsvtv$ fq468-projection-normalizer-capture-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,reset rst-low :cond rl-c :output rst-low-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_lock_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "upstream_fault_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string p "range_fault_o") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "compute_cycles_q") cycles :cond cycles-c :output cycles-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string p "fixed_layer_i") layer :cond layer-c :output offered-layer)
          (,(concatenate 'string p "fixed_job_i") job :cond job-c :output offered-job)
          (,(concatenate 'string p "input_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "input_row_index_i") row :cond row-c :output row-seen)
          (,(concatenate 'string p "input_last_i") last-row :cond last-c :output last-seen)
          (,(concatenate 'string p "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string p "capture_index_q") cursor :cond cursor-c :output cursor-seen))
         :outputs
         ((,(concatenate 'string p "start_ready_o") start-ready)
          (,(concatenate 'string p "input_ready_o") input-ready)
          (,(concatenate 'string p "record_write_enable") record-write)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset rst-rise :cond rr-c :output rst-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset rst-after :cond ra-c :output rst-after-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "layer_q") next-layer)
          (,(concatenate 'string p "job_q") next-job)
          (,(concatenate 'string p "rows_q") next-rows)
          (,(concatenate 'string p "capture_index_q") next-cursor)
          (,(concatenate 'string p "scan_index_q") next-scan)
          (,(concatenate 'string p "candidate_q") next-candidate)
          (,(concatenate 'string p "any_nonzero_q") next-nonzero)
          (,(concatenate 'string p "all_fit_q") next-all-fit)))))))

(fq468-define-projection-normalizer-capture-ports)

(defmacro fq468-define-projection-normalizer-capture-gate ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer."))
    `(defsvtv$ fq468-projection-normalizer-capture-gate :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "input_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "input_ready_o") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "input_row_index_i") row :cond row-c :output row-seen)
          (,(concatenate 'string p "input_last_i") last-row :cond last-c :output last-seen)
          (,(concatenate 'string p "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string p "capture_index_q") cursor :cond cursor-c :output cursor-seen))
         :outputs ((,(concatenate 'string p "record_write_enable") write-enable)))))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-capture-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-capture-ports fq468-projection-normalizer-capture-data
     :svtv-spec fq468-projection-normalizer-capture-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-qkv-start-algebra
     :svtv fq468-projection-normalizer-capture-ports :svtv-spec fq468-projection-normalizer-capture-spec
     :input-vars () :spec-override-vars () :override-vars (cycles layer job)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
                             (locked 1) (clear 0) (upstream 0) (fault 0)
                             (phase 0) (start 1) (valid 0))
     :unsigned-byte-hyps t :output-vars (start-ready next-phase next-layer next-job next-rows next-cursor)
     :hyp (and (< cycles 2000000) (< layer 6) (member-equal job '(0 1 2)))
     :concl (and (equal start-ready 1) (equal next-phase 1)
                 (equal next-layer layer) (equal next-job job)
                 (equal next-rows (if (equal job 0) 256 128)) (equal next-cursor 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-accepts-the-qkv-job-and-initializes-capture
     :svtv-spec-thmname fq468-projection-normalizer-qkv-start-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-qkv-capture-algebra
     :svtv fq468-projection-normalizer-capture-ports :svtv-spec fq468-projection-normalizer-capture-spec
     :input-vars () :spec-override-vars () :override-vars (cycles valid row last-row rows cursor)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
                             (locked 1) (clear 0) (upstream 0) (fault 0)
                             (phase 1) (start 0))
     :unsigned-byte-hyps t :output-vars (input-ready record-write next-phase next-cursor)
     :hyp (and (< cycles 1999999) (member-equal rows '(128 256)) (< cursor rows))
     :concl (let ((ordered (and (equal row cursor)
                                (equal last-row (if (equal (+ 1 cursor) rows) 1 0)))))
              (and (equal input-ready 1)
                   (equal record-write (if (and (equal valid 1) ordered) 1 0))
                   (equal next-phase (cond ((equal valid 0) 1) ((not ordered) 15)
                                           ((equal last-row 1) 2) (t 1)))
                   (equal next-cursor (if (and (equal valid 1) ordered (equal last-row 0))
                                          (+ 1 cursor) cursor))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-capture-writes-and-advances-on-the-ordered-row
     :svtv-spec-thmname fq468-projection-normalizer-qkv-capture-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-last-capture-seeds-the-scan-algebra
     :svtv fq468-projection-normalizer-capture-ports :svtv-spec fq468-projection-normalizer-capture-spec
     :input-vars () :spec-override-vars () :override-vars (cycles rows cursor row)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
                             (locked 1) (clear 0) (upstream 0) (fault 0)
                             (phase 1) (start 0) (valid 1) (last-row 1))
     :unsigned-byte-hyps t :output-vars (next-scan next-candidate next-nonzero next-all-fit)
     :hyp (and (< cycles 1999999) (member-equal rows '(128 256)) (equal row cursor)
               (equal (+ 1 cursor) rows))
     :concl (and (equal next-scan 0) (equal next-candidate 224)
                 (equal next-nonzero 0) (equal next-all-fit 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-last-capture-initializes-the-selection-scan
     :svtv-spec-thmname fq468-projection-normalizer-last-capture-seeds-the-scan-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(fq468-define-projection-normalizer-capture-gate)
(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-capture-gate-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-capture-gate
     fq468-projection-normalizer-capture-gate-data
     :svtv-spec fq468-projection-normalizer-capture-gate-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-capture-gate-algebra
     :svtv fq468-projection-normalizer-capture-gate
     :svtv-spec fq468-projection-normalizer-capture-gate-spec
     :input-vars () :spec-override-vars ()
     :override-vars (valid ready row last-row rows cursor)
     :unsigned-byte-hyps t :output-vars (write-enable)
     :hyp t
     :concl (equal write-enable
                   (if (and (equal valid 1) (equal ready 1)
                            (equal row cursor)
                            (equal last-row (if (equal cursor (loghead 10 (1- rows))) 1 0)))
                       1 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-write-enable-checks-the-accepted-row-and-last
     :svtv-spec-thmname fq468-projection-normalizer-capture-gate-algebra
     :eliminate-override-vars :all :rule-classes nil)))
