(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-ddr-shared-write-admission-ports ()
  (let ((p "u_machine.u_shared.u_kv_admission."))
    `(defsvtv$ fq468-kv-ddr-shared-write-admission-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "count_q") count :cond count-c :output count-seen)
          (,(concatenate 'string p "wr_ptr_q") wr :cond wr-c :output wr-seen)
          (,(concatenate 'string p "rd_ptr_q") rd :cond rd-c :output rd-seen)
          (,(concatenate 'string p "in_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "in_write_i") write :cond write-c :output write-seen)
          (,(concatenate 'string p "in_addr_i") address :cond address-c :output address-seen)
          (,(concatenate 'string p "in_data_i") data :cond data-c :output data-seen))
         :outputs
         ((,(concatenate 'string p "push") push)
          (,(concatenate 'string p "pop") pop)))
        (:label rise :inputs (("app_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "in_valid_i") valid-rise :cond valid-r-c :output valid-rise-seen)
          (,(concatenate 'string p "in_write_i") write-rise :cond write-r-c :output write-rise-seen)
          (,(concatenate 'string p "in_addr_i") address-rise :cond address-r-c :output address-rise-seen)
          (,(concatenate 'string p "in_data_i") data-rise :cond data-r-c :output data-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "count_q") next-count)
          (,(concatenate 'string p "rd_ptr_q") next-read)
          (,(concatenate 'string p "out_valid_o") next-valid)
          (,(concatenate 'string p "out_write_o") next-write)
          (,(concatenate 'string p "out_addr_o") next-word)
          (,(concatenate 'string p "out_data_o") next-data)))))))

(fq468-define-kv-ddr-shared-write-admission-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-write-admission-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-write-admission-ports fq468-kv-ddr-shared-write-admission-data
     :svtv-spec fq468-kv-ddr-shared-write-admission-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-write-admission-algebra
     :svtv fq468-kv-ddr-shared-write-admission-ports :svtv-spec fq468-kv-ddr-shared-write-admission-spec
     :input-vars () :spec-override-vars () :override-vars (wr address data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (count 0) (rd wr) (valid 1) (valid-rise 1) (write 1) (write-rise 1)
                             (address-rise address) (data-rise data))
     :unsigned-byte-hyps t :output-vars (push pop next-count next-read next-valid next-write next-word next-data)
     :concl (and (equal push 1) (equal pop 0)
                 (equal next-count 1) (equal next-read wr) (equal next-valid 1)
                 (equal next-write 1) (equal next-word address) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-admission-queue-publishes-the-accepted-write-at-its-head
     :svtv-spec-thmname fq468-kv-ddr-shared-write-admission-algebra
     :eliminate-override-vars :all :rule-classes nil)))
