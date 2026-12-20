(in-package "SV")

(include-book "embedding-queue-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-layer-rsp-queue-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_layer_model_response_queue.count_q" count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.wr_ptr_q" wr :cond wr-test :output wr-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.rd_ptr_q" rd :cond rd-test :output rd-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.in_valid_i" valid :cond valid-test :output valid-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.out_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.reset_n" reset :cond reset-test :output reset-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.in_write_i" fault :cond fault-test :output fault-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.write_q" fault-mem :cond fault-mem-test :output fault-mem-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.in_data_i" word :cond word-test :output word-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.data_q" word-mem :cond word-mem-test :output word-mem-seen))
   :outputs
   (("u_machine.u_machine.u_layer_model_response_queue.in_ready_o" in-ready)
    ("u_machine.u_machine.u_layer_model_response_queue.out_valid_o" out-valid)
    ("u_machine.u_machine.u_layer_model_response_queue.push" push-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.pop" pop-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.out_write_o" fault-out)
    ("u_machine.u_machine.u_layer_model_response_queue.out_data_o" word-out)))
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_layer_model_response_queue.reset_n" rise-reset :cond rise-reset-test :output rise-reset-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_layer_model_response_queue.reset_n" after-reset :cond after-reset-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_layer_model_response_queue.count_q" next-count)
    ("u_machine.u_machine.u_layer_model_response_queue.wr_ptr_q" next-wr)
    ("u_machine.u_machine.u_layer_model_response_queue.rd_ptr_q" next-rd)
    ("u_machine.u_machine.u_layer_model_response_queue.write_q" next-fault-mem)
    ("u_machine.u_machine.u_layer_model_response_queue.data_q" next-word-mem)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-layer-rsp-queue-data)
 (make-event '(def-svtv-refinement fq468-layer-rsp-queue-edge fq468-layer-rsp-queue-data
               :svtv-spec fq468-layer-rsp-queue-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-control-step-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr rd valid ready)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t
    :output-vars (in-ready out-valid push-seen pop-seen next-count next-wr next-rd)
    :hyp (<= count 2)
    :concl (let ((push (fq468-q2-push count valid))
                 (pop (fq468-q2-pop count ready)))
             (and (equal in-ready (if (equal count 2) 0 1))
                  (equal out-valid (if (equal count 0) 0 1))
                  (equal push-seen push) (equal pop-seen pop)
                  (equal next-count (+ (- count pop) push))
                  (equal next-wr (fq468-q2-next-pointer wr push))
                  (equal next-rd (fq468-q2-next-pointer rd pop))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-control-step
    :svtv-spec-thmname fq468-layer-rsp-queue-control-step-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-clears-on-reset-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars ()
    :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 0))
    :unsigned-byte-hyps t :output-vars (next-count next-wr next-rd)
    :concl (and (equal next-count 0) (equal next-wr 0) (equal next-rd 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-clears-on-reset
    :svtv-spec-thmname fq468-layer-rsp-queue-clears-on-reset-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-fault-cell-0-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (fault-mem (4vec hi lo)) (fault (4vec word-hi word-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-fault-mem)
    :output-parts ((4vec-part-select 1 1 next-fault-mem))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (<= count 2) (and (unsigned-byte-p 2 hi) (unsigned-byte-p 2 lo))
              (unsigned-byte-p 1 word-hi) (unsigned-byte-p 1 word-lo)
              (integerp (if (and (equal (fq468-q2-push count valid) 1) (equal wr 0))
                    (4vec word-hi word-lo)
                  (4vec-part-select 1 1 (4vec hi lo)))))
    :concl (equal (4vec-part-select 1 1 next-fault-mem) (if (and (equal (fq468-q2-push count valid) 1) (equal wr 0))
                    (4vec word-hi word-lo)
                  (4vec-part-select 1 1 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-fault-cell-0
    :svtv-spec-thmname fq468-layer-rsp-queue-fault-cell-0-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-fault-cell-1-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (fault-mem (4vec hi lo)) (fault (4vec word-hi word-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-fault-mem)
    :output-parts ((4vec-part-select 0 1 next-fault-mem))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (<= count 2) (and (unsigned-byte-p 2 hi) (unsigned-byte-p 2 lo))
              (unsigned-byte-p 1 word-hi) (unsigned-byte-p 1 word-lo)
              (integerp (if (and (equal (fq468-q2-push count valid) 1) (equal wr 1))
                    (4vec word-hi word-lo)
                  (4vec-part-select 0 1 (4vec hi lo)))))
    :concl (equal (4vec-part-select 0 1 next-fault-mem) (if (and (equal (fq468-q2-push count valid) 1) (equal wr 1))
                    (4vec word-hi word-lo)
                  (4vec-part-select 0 1 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-fault-cell-1
    :svtv-spec-thmname fq468-layer-rsp-queue-fault-cell-1-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-fault-head-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (rd)
    :override-var-bindings ((fault-mem (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (fault-out)
    :hyp (and (unsigned-byte-p 2 hi) (unsigned-byte-p 2 lo)
              (integerp (4vec-part-select (if (equal rd 0) 1 0) 1 (4vec hi lo))))
    :concl (equal fault-out (4vec-part-select (if (equal rd 0) 1 0) 1 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-fault-head
    :svtv-spec-thmname fq468-layer-rsp-queue-fault-head-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-word-cell-0-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (word-mem (4vec hi lo)) (word (4vec word-hi word-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-word-mem)
    :output-parts ((4vec-part-select 256 256 next-word-mem))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (<= count 2) (and (unsigned-byte-p 512 hi) (unsigned-byte-p 512 lo))
              (unsigned-byte-p 256 word-hi) (unsigned-byte-p 256 word-lo)
              (integerp (if (and (equal (fq468-q2-push count valid) 1) (equal wr 0))
                    (4vec word-hi word-lo)
                  (4vec-part-select 256 256 (4vec hi lo)))))
    :concl (equal (4vec-part-select 256 256 next-word-mem) (if (and (equal (fq468-q2-push count valid) 1) (equal wr 0))
                    (4vec word-hi word-lo)
                  (4vec-part-select 256 256 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-word-cell-0
    :svtv-spec-thmname fq468-layer-rsp-queue-word-cell-0-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-word-cell-1-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (word-mem (4vec hi lo)) (word (4vec word-hi word-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-word-mem)
    :output-parts ((4vec-part-select 0 256 next-word-mem))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (<= count 2) (and (unsigned-byte-p 512 hi) (unsigned-byte-p 512 lo))
              (unsigned-byte-p 256 word-hi) (unsigned-byte-p 256 word-lo)
              (integerp (if (and (equal (fq468-q2-push count valid) 1) (equal wr 1))
                    (4vec word-hi word-lo)
                  (4vec-part-select 0 256 (4vec hi lo)))))
    :concl (equal (4vec-part-select 0 256 next-word-mem) (if (and (equal (fq468-q2-push count valid) 1) (equal wr 1))
                    (4vec word-hi word-lo)
                  (4vec-part-select 0 256 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-word-cell-1
    :svtv-spec-thmname fq468-layer-rsp-queue-word-cell-1-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-rsp-queue-word-head-algebra
    :svtv fq468-layer-rsp-queue-edge :svtv-spec fq468-layer-rsp-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (rd)
    :override-var-bindings ((word-mem (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (word-out)
    :hyp (and (unsigned-byte-p 512 hi) (unsigned-byte-p 512 lo)
              (integerp (4vec-part-select (if (equal rd 0) 256 0) 256 (4vec hi lo))))
    :concl (equal word-out (4vec-part-select (if (equal rd 0) 256 0) 256 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-rsp-queue-word-head
    :svtv-spec-thmname fq468-layer-rsp-queue-word-head-algebra
    :eliminate-override-vars :all :rule-classes nil))
)
