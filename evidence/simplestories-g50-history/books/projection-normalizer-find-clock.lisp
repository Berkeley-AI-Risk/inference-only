(in-package "SV")

(include-book "projection-normalizer-record-ram-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-normalizer-find-clock ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer."))
    `(defsvtv$ fq468-projection-normalizer-find-clock :design *g50-board-design*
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
          (,(concatenate 'string path "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string path "scan_index_q") scan :cond scan-c :output scan-seen)
          (,(concatenate 'string path "candidate_q") candidate :cond candidate-c :output candidate-seen)
          (,(concatenate 'string path "all_fit_q") all-fit :cond all-fit-c :output all-fit-seen)
          (,(concatenate 'string path "shift_client_q") client :cond client-c :output client-seen)
          (,(concatenate 'string path "u_shift.request_ready_o") shift-ready :cond shift-ready-c :output request-ready-seen)
          (,(concatenate 'string path "shift_response_valid") response :cond response-c :output response-seen)
          (,(concatenate 'string path "shift_response_result") response-word :cond response-word-c :output response-word-seen)
          (,(concatenate 'string path "shift_response_fault") response-fault :cond response-fault-c :output response-fault-seen))
         :outputs ((,(concatenate 'string path "record_read_enable") read-enable)
                   (,(concatenate 'string path "u_shift.request_valid_i") request-valid)
                   (,(concatenate 'string path "u_shift.request_shift_i") request-shift)
                   (,(concatenate 'string path "u_shift.request_value_i[49:0]") request-raw)
                   (,(concatenate 'string path "shift_response_ready") response-ready)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "rst_n") rise-reset :cond rise-reset-c :output rise-reset-seen)
          (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-c :output rise-clear-seen)
          (,(concatenate 'string path "model_lock_i") rise-lock :cond rise-lock-c :output rise-lock-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "rst_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs ((,(concatenate 'string path "state_q") next-phase)
                   (,(concatenate 'string path "rows_q") next-rows)
                   (,(concatenate 'string path "scan_index_q") next-scan)
                   (,(concatenate 'string path "candidate_q") next-candidate)
                   (,(concatenate 'string path "all_fit_q") next-all-fit)
                   (,(concatenate 'string path "shift_client_q") next-client)
                   (,(concatenate 'string path "range_fault_o") next-fault)))))))

(fq468-define-projection-normalizer-find-clock)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-find-clock-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-find-clock fq468-projection-normalizer-find-clock-data
     :svtv-spec fq468-projection-normalizer-find-clock-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-shift-read-algebra
     :svtv fq468-projection-normalizer-find-clock :svtv-spec fq468-projection-normalizer-find-clock-spec
     :input-vars () :spec-override-vars () :override-vars (phase cycles rows scan candidate all-fit)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (read-enable next-phase next-rows next-scan next-candidate next-all-fit)
     :hyp (and (< cycles 1999999) (member-equal phase '(4 7)))
     :concl (and (equal read-enable 1) (equal next-phase (+ 1 phase))
                 (equal next-rows rows) (equal next-scan scan)
                 (equal next-candidate candidate) (equal next-all-fit all-fit))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-find-or-write-read-loads-the-record-for-shifting
     :svtv-spec-thmname fq468-projection-normalizer-shift-read-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-issues-shift-algebra
     :svtv fq468-projection-normalizer-find-clock :svtv-spec fq468-projection-normalizer-find-clock-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase cycles record rows scan candidate all-fit shift-ready client)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0))
     :unsigned-byte-hyps t
     :output-vars (request-valid request-raw request-shift next-phase next-client
                   next-rows next-scan next-candidate next-all-fit)
     :hyp (and (< cycles 1999999) (member-equal phase '(5 8)))
     :concl (and (equal request-valid 1) (equal request-raw (loghead 50 record))
                 (equal request-shift (loghead 9 (- (logext 8 candidate) (logext 8 (logtail 50 record)))))
                 (equal next-phase (if (equal shift-ready 1) 6 phase))
                 (equal next-client (if (equal shift-ready 1) (if (equal phase 5) 0 1) client))
                 (equal next-rows rows) (equal next-scan scan)
                 (equal next-candidate candidate) (equal next-all-fit all-fit))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-issues-the-selected-record-and-exponent-difference
     :svtv-spec-thmname fq468-projection-normalizer-issues-shift-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-find-response-algebra
     :svtv fq468-projection-normalizer-find-clock :svtv-spec fq468-projection-normalizer-find-clock-spec
     :input-vars () :spec-override-vars ()
     :override-vars (cycles rows scan candidate all-fit response response-word response-fault)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0) (phase 6) (client 0))
     :unsigned-byte-hyps t :output-vars (response-ready next-phase next-rows next-scan next-candidate next-all-fit next-fault)
     :hyp (and (< cycles 1999999) (< scan rows) (<= rows 682)
               (<= -32 (logext 8 candidate)) (<= (logext 8 candidate) 31))
     :concl
     (let* ((last (equal (+ 1 scan) rows))
            (received (equal response 1))
            (word (logext 64 response-word))
            (fit (and (equal response-fault 0) (<= -32767 word) (<= word 32767)))
            (complete (and last fit (equal all-fit 1)))
            (failed (and received (or (equal response-fault 1)
                                      (and last (not complete) (equal (logext 8 candidate) 31)))))
            (retry (and received last (not complete) (not failed))))
       (and (equal response-ready 1)
            (equal next-phase (cond ((not received) 6) (failed 15) (complete 7) (t 4)))
            (equal next-rows rows)
            (equal next-scan (cond ((not received) scan) (last 0) (failed scan) (t (+ 1 scan))))
            (equal next-candidate (if retry (loghead 8 (+ 1 (logext 8 candidate))) candidate))
            (equal next-all-fit (cond ((not received) all-fit) (retry 1) (fit all-fit) (t 0)))
            (equal next-fault (if failed 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-find-response-updates-the-candidate-or-enters-write
     :svtv-spec-thmname fq468-projection-normalizer-find-response-algebra
     :eliminate-override-vars :all :rule-classes nil)))
