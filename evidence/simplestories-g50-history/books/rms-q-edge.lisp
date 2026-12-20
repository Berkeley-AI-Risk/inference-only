(in-package "SV")

(include-book "q-column-zero"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; This is the physical RMS scratch RAM. Row zero is the high 16 bits of
; the 256-by-16 array. Other rows may carry four-state values.
(defsvtv$ fq468-rms-zero-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_write_enable_i"
     write-enable :cond write-c :output write-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_write_address_i"
     write-address :cond address-c :output write-address-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_write_data_i"
     write-data :cond data-c :output write-data-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.payload_mem"
     memory :cond memory-c :output memory-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_read_enable_i"
     read-enable :cond read-c :output read-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_read_address_i"
     read-address :cond read-address-c :output read-address-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_read_data_o"
     read-latch :cond latch-c :output latch-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.payload_mem" next-memory)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_read_data_o" next-latch)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-rms-zero-data)
 (make-event '(def-svtv-refinement fq468-rms-zero-edge fq468-rms-zero-data
               :svtv-spec fq468-rms-zero-spec :inclusive-overridekeys t
               :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-write-rms-zero-algebra
     :svtv fq468-rms-zero-edge :svtv-spec fq468-rms-zero-spec
     :input-vars () :spec-override-vars () :override-vars (write-enable write-address write-data)
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select 4080 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (equal write-enable 1) (equal write-address 0))
     :concl (equal (4vec-part-select 4080 16 next-memory) write-data)))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-rms-write-zero-stores-its-input
     :svtv-spec-thmname fq468-write-rms-zero-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fq468-retain-rms-zero-algebra
     :svtv fq468-rms-zero-edge :svtv-spec fq468-rms-zero-spec
     :input-vars () :spec-override-vars () :override-vars (write-enable write-address)
     :override-var-bindings ((memory (4vec hi lo))) :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select 4080 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
               (or (equal write-enable 0) (not (equal write-address 0)))
               (integerp (4vec-part-select 4080 16 (4vec hi lo))))
     :concl (equal (4vec-part-select 4080 16 next-memory)
                   (4vec-part-select 4080 16 (4vec hi lo)))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-rms-unselected-write-preserves-zero
     :svtv-spec-thmname fq468-retain-rms-zero-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm fq468-rms-read-zero-algebra
     :svtv fq468-rms-zero-edge :svtv-spec fq468-rms-zero-spec
     :input-vars () :spec-override-vars () :override-vars (read-enable read-address)
     :override-var-bindings ((memory (4vec hi lo))) :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (next-latch)
     :hyp (and (unsigned-byte-p 4096 hi) (unsigned-byte-p 4096 lo)
               (equal read-enable 1) (equal read-address 0)
               (integerp (4vec-part-select 4080 16 (4vec hi lo))))
     :concl (equal next-latch (4vec-part-select 4080 16 (4vec hi lo)))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-rms-read-zero-captures-the-cell
     :svtv-spec-thmname fq468-rms-read-zero-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fq468-rms-latch-hold-algebra
     :svtv fq468-rms-zero-edge :svtv-spec fq468-rms-zero-spec
     :input-vars () :spec-override-vars () :override-vars (read-enable read-latch)
     :unsigned-byte-hyps t :output-vars (next-latch)
     :hyp (equal read-enable 0)
     :concl (equal next-latch read-latch)))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-rms-disabled-read-holds
     :svtv-spec-thmname fq468-rms-latch-hold-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-rms-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-rms-zero-edge-fsm-output-map))) (nth k outs)))

(defund fq468-rms-zero (k outs)
  (4vec-part-select 4080 16 (fq468-rms-pin 'memory-seen k outs)))

(in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs lhs-eval-zx
                   fq468-rms-zero-edge-fsm-constraints fq468-memory-edge-fsm-constraints
                   acl2::ssv-rms-norm acl2::ssv-embedding
                   4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                   nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))

(local (defthm fq468-rms-4vec-reconstruct
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defund fq468-rms-zero-write (k envs outs)
  (and (fq468-clock (fq468-rms-zero-edge-fsm-constraints) k envs outs)
       (equal (fq468-rms-pin 'write-seen k outs) 1)
       (equal (fq468-rms-pin 'write-address-seen k outs) 0)
       (unsigned-byte-p 16 (fq468-rms-pin 'write-data-seen k outs))))

(defund fq468-rms-zero-untouched (k envs outs)
  (let ((memory (fq468-rms-pin 'memory-seen k outs))
        (write (fq468-rms-pin 'write-seen k outs))
        (address (fq468-rms-pin 'write-address-seen k outs)))
    (and (fq468-clock (fq468-rms-zero-edge-fsm-constraints) k envs outs)
         (unsigned-byte-p 4096 (4vec->upper memory))
         (unsigned-byte-p 4096 (4vec->lower memory))
         (unsigned-byte-p 1 write)
         (unsigned-byte-p 8 address)
         (or (equal write 0) (not (equal address 0))))))

(defthm fq468-rms-zero-after-write
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-rms-zero-write k envs outs)
             (equal (fq468-rms-zero (+ 2 k) outs)
                    (fq468-rms-pin 'write-data-seen k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-rms-write-zero-stores-its-input
                                   (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (enable fq468-rms-zero-write fq468-rms-zero
                              fq468-rms-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-rms-zero-retains-one-edge
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-rms-zero-untouched k envs outs)
                  (integerp (fq468-rms-zero k outs)))
             (equal (fq468-rms-zero (+ 2 k) outs)
                    (fq468-rms-zero k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-rms-unselected-write-preserves-zero
                                   (base-cycle k) (base-cycle+2 (+ 2 k))
                                   (hi (4vec->upper (fq468-rms-pin 'memory-seen k (fq468-outputs envs initst))))
                                   (lo (4vec->lower (fq468-rms-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (enable fq468-rms-zero-untouched fq468-rms-zero
                              fq468-rms-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-rms-zero-no-overwrite (n k envs outs)
  (if (zp n)
      t
    (and (fq468-rms-zero-untouched k envs outs)
         (fq468-rms-zero-no-overwrite (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-rms-zero-keeps-its-value-until-overwritten
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-rms-zero-no-overwrite n k envs outs)
                  (integerp (fq468-rms-zero k outs)))
             (equal (fq468-rms-zero (fq468-after-clocks n k) outs)
                    (fq468-rms-zero k outs))))
  :hints (("Goal" :induct (fq468-rms-zero-no-overwrite n k envs (fq468-outputs envs initst))
           :in-theory (enable fq468-rms-zero-no-overwrite fq468-after-clocks)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-rms-zero-retains-one-edge :do-not-induct t))
  :rule-classes nil)


; The controller admits an RMS result only at the corresponding physical
; scratch write. The Q-load mux is observed at the projection input pin.
(defsvtv$ fq468-rms-route-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.engine_state_q" engine :cond engine-c :output engine-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.current_stage_q" stage :cond stage-c :output stage-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.fault_q" fault :cond fault-c :output fault-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.clear_i" clear :cond clear-c :output clear-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.model_lock_i" locked :cond locked-c :output locked-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.upstream_fault_i" upstream :cond upstream-c :output upstream-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.child_fault" child :cond child-c :output child-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.rms_result_valid" result-valid :cond result-valid-c :output result-valid-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.rms_result_index" result-row :cond result-row-c :output result-row-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.rms_result_last" result-last :cond result-last-c :output result-last-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.output_index_q" output-index :cond output-index-c :output output-index-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.rms_ram_read_data" scratch-word :cond scratch-word-c :output scratch-word-seen))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.rms_ram_write_enable" store)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_rms_scratch.private_write_address_i" store-address)
    ("u_machine.u_machine.u_six_layers.u_datapath.rms_result_ready" rms-ready)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_i" q-input)
    ("u_machine.u_machine.u_six_layers.u_datapath.rms_result_mantissa" rms-word)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_machine.u_six_layers.u_datapath.rms_result_ready" ready-after)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-rms-route-data)
 (make-event '(def-svtv-refinement fq468-rms-route-edge fq468-rms-route-data
              :svtv-spec fq468-rms-route-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-rms-route-store-algebra
     :svtv fq468-rms-route-edge :svtv-spec fq468-rms-route-spec
     :input-vars () :spec-override-vars ()
     :override-vars (engine fault clear locked upstream child
                     result-valid result-row result-last output-index)
     :unsigned-byte-hyps t :output-vars (rms-ready store)
     :hyp (and (equal engine 1) (equal fault 0) (equal clear 0)
               (equal locked 1) (equal upstream 0) (equal child 0)
               (equal result-valid 1) (equal result-row 0)
               (equal result-last 0) (equal output-index 0))
     :concl (and (equal rms-ready 1) (equal store 1))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-ordered-rms-result-zero-enables-its-scratch-write
     :svtv-spec-thmname fq468-rms-route-store-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fq468-rms-route-load-algebra
     :svtv fq468-rms-route-edge :svtv-spec fq468-rms-route-spec
     :input-vars () :spec-override-vars () :override-vars (engine stage fault clear scratch-word)
     :unsigned-byte-hyps t :output-vars (q-input)
     :hyp (and (equal engine 2) (equal stage 1) (equal fault 0) (equal clear 0))
     :concl (equal q-input scratch-word)))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-q-mux-selects-the-physical-rms-latch
     :svtv-spec-thmname fq468-rms-route-load-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-rms-route-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-rms-route-edge-fsm-output-map))) (nth k outs)))
