(in-package "SV")

(include-book "kv-ddr-shared-write-command-hold-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-shared-queue-with-head (width read-pointer head other)
  (if (equal read-pointer 1)
      (4vec-concat width head other)
    (4vec-concat width other head)))

(defmacro fq468-define-kv-ddr-shared-write-admission-hold-ports ()
  (let ((p "u_machine.u_shared.u_kv_admission.")
        (s "u_machine.u_shared."))
    `(defsvtv$ fq468-kv-ddr-shared-write-admission-hold-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond rl-c :output reset-low-seen)
          (,(concatenate 'string s "fault_o") fault-low :cond fl-c :output fault-low-seen)
          (,(concatenate 'string s "kv_owner_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string s "kv_backend_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "count_q") count :cond count-c :output count-seen)
          (,(concatenate 'string p "rd_ptr_q") read-pointer :cond rd-c :output rd-seen)
          (,(concatenate 'string p "write_q") writes :cond writes-c :output writes-seen)
          (,(concatenate 'string p "addr_q") addresses :cond addresses-c :output addresses-seen)
          (,(concatenate 'string p "data_q") words :cond words-c :output words-seen))
         :outputs
         ((,(concatenate 'string p "push") push)
          (,(concatenate 'string p "pop") pop)
          (,(concatenate 'string p "out_valid_o") valid)
          (,(concatenate 'string p "out_write_o") writing)
          (,(concatenate 'string p "out_addr_o") address)
          (,(concatenate 'string p "out_data_o") data)))
        (:label middle :inputs (("app_clk_i" app-edge))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-rise :cond rr-c :output reset-rise-seen)
          (,(concatenate 'string s "fault_o") fault-rise :cond fr-c :output fault-rise-seen)
          (,(concatenate 'string s "kv_backend_ready") ready-rise :cond ready-r-c :output ready-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-after :cond ra-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "count_q") next-count)
          (,(concatenate 'string p "rd_ptr_q") next-read)
          (,(concatenate 'string p "out_valid_o") next-valid)
          (,(concatenate 'string p "out_write_o") next-writing)
          (,(concatenate 'string p "out_addr_o") next-address)
          (,(concatenate 'string p "out_data_o") next-data)))))))

(fq468-define-kv-ddr-shared-write-admission-hold-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-write-admission-hold-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-write-admission-hold-ports
     fq468-kv-ddr-shared-write-admission-hold-data
     :svtv-spec fq468-kv-ddr-shared-write-admission-hold-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-write-admission-hold-algebra
     :svtv fq468-kv-ddr-shared-write-admission-hold-ports
     :svtv-spec fq468-kv-ddr-shared-write-admission-hold-spec
     :input-vars (app-edge) :spec-override-vars () :override-vars (read-pointer ready)
     :override-var-bindings
     ((reset-low 1) (reset-rise 1) (reset-after 1)
      (fault-low 0) (fault-rise 0) (owner 1) (count 1) (ready-rise ready)
      (writes (fq468-kv-ddr-shared-queue-with-head 1 read-pointer 1 (4vec wh wl)))
      (addresses (fq468-kv-ddr-shared-queue-with-head 19 read-pointer address-in (4vec ah al)))
      (words (fq468-kv-ddr-shared-queue-with-head 256 read-pointer data-in (4vec dh dl))))
     :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t
     :hyp (and (fq468-kv-ddr-shared-command-waits app-edge ready)
               (unsigned-byte-p 19 address-in) (unsigned-byte-p 256 data-in)
               (unsigned-byte-p 1 wh) (unsigned-byte-p 1 wl)
               (unsigned-byte-p 19 ah) (unsigned-byte-p 19 al)
               (unsigned-byte-p 256 dh) (unsigned-byte-p 256 dl))
     :enable (fq468-kv-ddr-shared-queue-with-head fq468-kv-ddr-shared-command-waits)
     :output-vars (push pop valid writing address data next-count next-read
                   next-valid next-writing next-address next-data)
     :concl (and (equal push 0) (equal pop ready)
                 (equal valid 1) (equal writing 1) (equal address address-in) (equal data data-in)
                 (equal next-count 1) (equal next-read read-pointer)
                 (equal next-valid 1) (equal next-writing 1)
                 (equal next-address address-in) (equal next-data data-in))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-admission-keeps-its-owned-head-until-arbitration
     :svtv-spec-thmname fq468-kv-ddr-shared-write-admission-hold-algebra
     :eliminate-override-vars :all :rule-classes nil)))
