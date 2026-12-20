(in-package "SV")

(include-book "projection-normalizer-record-ram-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "nrm-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-normalizer-fit-pipeline ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer."))
    `(defsvtv$ fq468-projection-normalizer-fit-pipeline :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "model_lock_i") lock :cond lock-c :output lock-seen)
          (,(concatenate 'string path "upstream_fault_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string path "range_fault_o") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string path "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string path "input_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "compute_cycles_q") cycles :cond cycles-c :output cycles-seen)
          (,(concatenate 'string path "record_read_q") record :cond record-c :output record-seen)
          (,(concatenate 'string path "fit_length_pipe_q") length-bits :cond length-c :output length-seen)
          (,(concatenate 'string path "fit_source_pipe_q") source :cond source-c :output source-seen)
          (,(concatenate 'string path "fit_zero_pipe_q") zero :cond zero-c :output zero-seen)
          (,(concatenate 'string path "fit_first_pipe_q") first-fit :cond first-c :output first-seen)
          (,(concatenate 'string path "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string path "scan_index_q") scan :cond scan-c :output scan-seen)
          (,(concatenate 'string path "candidate_q") candidate :cond candidate-c :output candidate-seen)
          (,(concatenate 'string path "any_nonzero_q") nonzero :cond nonzero-c :output nonzero-seen))
         :outputs ((,(concatenate 'string path "record_read_enable") read-enable)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "rst_n") rise-reset :cond rise-reset-c :output rise-reset-seen)
          (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-c :output rise-clear-seen)
          (,(concatenate 'string path "model_lock_i") rise-lock :cond rise-lock-c :output rise-lock-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "rst_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs ((,(concatenate 'string path "state_q") next-phase)
                   (,(concatenate 'string path "fit_length_pipe_q") next-length)
                   (,(concatenate 'string path "fit_source_pipe_q") next-source)
                   (,(concatenate 'string path "fit_zero_pipe_q") next-zero)
                   (,(concatenate 'string path "fit_first_pipe_q") next-first)
                   (,(concatenate 'string path "rows_q") next-rows)
                   (,(concatenate 'string path "scan_index_q") next-scan)
                   (,(concatenate 'string path "candidate_q") next-candidate)
                   (,(concatenate 'string path "any_nonzero_q") next-nonzero)
                   (,(concatenate 'string path "all_fit_q") next-all-fit)))))))

(fq468-define-projection-normalizer-fit-pipeline)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-fit-pipeline-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-fit-pipeline fq468-projection-normalizer-fit-pipeline-data
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-select-read-algebra
     :svtv fq468-projection-normalizer-fit-pipeline
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :input-vars () :spec-override-vars () :override-vars (cycles)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (phase 2) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (read-enable next-phase)
     :hyp (< cycles 1999999)
     :concl (and (equal read-enable 1) (equal next-phase 11))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-starts-fit-decode-on-a-select-read
     :svtv-spec-thmname fq468-projection-normalizer-select-read-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-select-bits-algebra
     :svtv fq468-projection-normalizer-fit-pipeline
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :input-vars () :spec-override-vars () :override-vars (cycles record)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (phase 11) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (next-phase next-length next-source next-zero)
     :hyp (< cycles 1999999)
     :concl
     (let ((raw (acl2::nrm-record-raw record)))
       (and (equal next-phase 12)
            (equal next-length (acl2::nrm-fit-length raw))
            (unsigned-byte-p 6 next-length)
            (<= next-length 50)
            (equal (logext 8 next-source) (acl2::nrm-record-exponent record))
            (unsigned-byte-p 8 next-source)
            (unsigned-byte-p 1 next-zero)
            (equal next-zero (if (equal raw 0) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-decodes-the-scanned-fit-record
     :svtv-spec-thmname fq468-projection-normalizer-select-bits-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-select-exponent-algebra
     :svtv fq468-projection-normalizer-fit-pipeline
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :input-vars () :spec-override-vars () :override-vars (cycles length-bits source zero)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (phase 12) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (next-phase next-zero next-first)
     :hyp (and (< cycles 1999999) (<= length-bits 50))
     :concl (and (equal next-phase 3)
                 (equal next-zero zero)
                 (unsigned-byte-p 8 next-first)
                 (equal (logext 8 next-first)
                        (acl2::nrm-first-fit length-bits (logext 8 source) zero)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-computes-the-scanned-fit-exponent
     :svtv-spec-thmname fq468-projection-normalizer-select-exponent-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-fit-decode-retention-algebra
     :svtv fq468-projection-normalizer-fit-pipeline
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :input-vars () :spec-override-vars () :override-vars (phase cycles rows scan candidate nonzero)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (next-rows next-scan next-candidate next-nonzero)
     :hyp (and (member-equal phase '(2 11 12)) (< cycles 1999999))
     :concl (and (equal next-rows rows) (equal next-scan scan)
                 (equal next-candidate candidate) (equal next-nonzero nonzero))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-retains-select-state-during-fit-decode
     :svtv-spec-thmname fq468-projection-normalizer-fit-decode-retention-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-select-eval-algebra
     :svtv fq468-projection-normalizer-fit-pipeline
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :input-vars () :spec-override-vars () :override-vars (cycles rows scan candidate nonzero first-fit zero)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (phase 3) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (next-phase next-rows next-scan next-candidate next-nonzero)
     :hyp (and (< cycles 1999999) (< scan rows) (<= rows 682))
     :concl
     (let* ((last (equal (+ 1 scan) rows))
            (have-value (or (equal zero 0) (equal nonzero 1)))
            (old (logext 8 candidate))
            (fit (logext 8 first-fit))
            (best (if (and (or last (equal zero 0)) (< old fit)) fit old)))
       (and (equal next-phase (cond ((not last) 2) (have-value 4) (t 7)))
            (equal next-rows rows)
            (equal next-scan (if last 0 (+ 1 scan)))
            (equal next-nonzero (if have-value 1 0))
            (unsigned-byte-p 8 next-candidate)
            (equal (logext 8 next-candidate) (if (and last (not have-value)) 0 best))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-select-eval-advances-the-fit-sweep
     :svtv-spec-thmname fq468-projection-normalizer-select-eval-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-select-terminal-algebra
     :svtv fq468-projection-normalizer-fit-pipeline
     :svtv-spec fq468-projection-normalizer-fit-pipeline-spec
     :input-vars () :spec-override-vars () :override-vars (cycles rows scan nonzero zero)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (phase 3) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (next-all-fit)
     :hyp (and (< cycles 1999999) (equal (+ 1 scan) rows))
     :concl (equal next-all-fit 1)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-normalizer-final-select-initializes-the-fit-flag
     :svtv-spec-thmname fq468-projection-normalizer-select-terminal-algebra
     :eliminate-override-vars :all :rule-classes nil)))
