(in-package "SV")

(include-book "kv-ddr-write-admission-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-addressed-write-packet (epoch layer position head word data)
  (fq468-kv-ddr-write-packet epoch layer position head word
                            (fq468-kv-write-shadow-address layer position head word) data))

(defmacro fq468-define-kv-ddr-app-fifo-capture-ports ()
  (let ((a "u_machine.u_boundary.app_boundary_i.")
        (f "u_machine.u_boundary.request_fifo_i."))
    `(defsvtv$ fq468-kv-ddr-app-fifo-capture-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string a "reset_n_i") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string a "terminal_fault_now") fault-low :cond fault-l-c :output fault-low-seen)
          (,(concatenate 'string a "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string a "offer_q") offered :cond offer-c :output offered-seen)
          (,(concatenate 'string a "return_valid_q") returning :cond return-c :output returning-seen)
          (,(concatenate 'string f "m_valid_q") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string f "m_data_q") packet :cond packet-c :output packet-seen))
         :outputs
         ((,(concatenate 'string a "request_descriptor_legal") legal)
          (,(concatenate 'string a "kv_recomputed_address") checked-address)
          (,(concatenate 'string f "destination_pop") pop)))
        (:label rise :inputs (("app_clk_i" 1))
         :overrides
         ((,(concatenate 'string a "reset_n_i") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string a "terminal_fault_now") fault-rise :cond fault-r-c :output fault-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides ((,(concatenate 'string a "reset_n_i") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string a "state_q") next-phase)
          (,(concatenate 'string a "offer_q") next-offered)
          (,(concatenate 'string a "offer_reject_q") next-rejected)
          (,(concatenate 'string a "offer_poison_q") next-poisoned)
          (,(concatenate 'string a "offer_kind_q") next-kind)
          (,(concatenate 'string a "offer_epoch_q") next-epoch)
          (,(concatenate 'string a "offer_write_q") next-writing)
          (,(concatenate 'string a "offer_address_q") next-address)
          (,(concatenate 'string a "offer_write_data_q") next-data)
          (,(concatenate 'string f "m_valid_q") next-valid)
          (,(concatenate 'string f "m_data_q") next-packet)))))))

(fq468-define-kv-ddr-app-fifo-capture-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-app-fifo-capture-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-app-fifo-capture-ports fq468-kv-ddr-app-fifo-capture-data
     :svtv-spec fq468-kv-ddr-app-fifo-capture-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-app-fifo-capture-algebra
     :svtv fq468-kv-ddr-app-fifo-capture-ports :svtv-spec fq468-kv-ddr-app-fifo-capture-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (fault-low 0) (fault-rise 0)
                             (phase 0) (offered 0) (returning 0) (valid 1)
                             (packet (fq468-kv-ddr-addressed-write-packet epoch layer position head word data)))
     :unsigned-byte-hyps t
     :hyp (and (unsigned-byte-p 1 epoch) (unsigned-byte-p 3 layer) (< layer 6)
               (unsigned-byte-p 12 position) (< position 2048)
               (unsigned-byte-p 1 head) (unsigned-byte-p 4 word) (< word 9)
               (unsigned-byte-p 256 data)
               (implies (equal word 8) (unsigned-byte-p 16 data)))
     :enable (fq468-kv-ddr-addressed-write-packet fq468-kv-ddr-write-packet fq468-kv-write-shadow-address)
     :output-vars (legal checked-address pop next-phase next-offered next-rejected next-poisoned next-kind next-epoch
                   next-writing next-address next-data next-valid next-packet)
     :concl (and (equal legal 1)
                 (equal checked-address (fq468-kv-write-shadow-address layer position head word))
                 (equal pop 0) (equal next-phase 0) (equal next-offered 1)
                 (equal next-rejected 0) (equal next-poisoned 0)
                 (equal next-kind 1) (equal next-epoch epoch) (equal next-writing 1)
                 (equal next-address (fq468-kv-write-shadow-address layer position head word))
                 (equal next-data data) (equal next-valid 1)
                 (equal next-packet (fq468-kv-ddr-addressed-write-packet epoch layer position head word data)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-app-captures-the-addressed-fifo-head-without-dequeuing-it
     :svtv-spec-thmname fq468-kv-ddr-app-fifo-capture-algebra
     :eliminate-override-vars :all :rule-classes nil)))
