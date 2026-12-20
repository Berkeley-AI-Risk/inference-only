(in-package "SV")

(include-book "embedding-queue-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-layer-req-queue-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_layer_model_request_queue.count_q" count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.wr_ptr_q" wr :cond wr-test :output wr-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.rd_ptr_q" rd :cond rd-test :output rd-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.in_valid_i" valid :cond valid-test :output valid-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.out_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.reset_n" reset :cond reset-test :output reset-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.in_addr_i" address :cond address-test :output address-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.addr_q" address-mem :cond address-mem-test :output address-mem-seen))
   :outputs
   (("u_machine.u_machine.u_layer_model_request_queue.in_ready_o" in-ready)
    ("u_machine.u_machine.u_layer_model_request_queue.out_valid_o" out-valid)
    ("u_machine.u_machine.u_layer_model_request_queue.push" push-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.pop" pop-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.out_addr_o" address-out)))
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_layer_model_request_queue.reset_n" rise-reset :cond rise-reset-test :output rise-reset-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_layer_model_request_queue.reset_n" after-reset :cond after-reset-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_layer_model_request_queue.count_q" next-count)
    ("u_machine.u_machine.u_layer_model_request_queue.wr_ptr_q" next-wr)
    ("u_machine.u_machine.u_layer_model_request_queue.rd_ptr_q" next-rd)
    ("u_machine.u_machine.u_layer_model_request_queue.addr_q" next-address-mem)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-layer-req-queue-data)
 (make-event '(def-svtv-refinement fq468-layer-req-queue-edge fq468-layer-req-queue-data
               :svtv-spec fq468-layer-req-queue-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-req-queue-control-step-algebra
    :svtv fq468-layer-req-queue-edge :svtv-spec fq468-layer-req-queue-spec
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
  '(def-svtv-to-fsm-thm fq468-g50-layer-req-queue-control-step
    :svtv-spec-thmname fq468-layer-req-queue-control-step-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-req-queue-clears-on-reset-algebra
    :svtv fq468-layer-req-queue-edge :svtv-spec fq468-layer-req-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars ()
    :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 0))
    :unsigned-byte-hyps t :output-vars (next-count next-wr next-rd)
    :concl (and (equal next-count 0) (equal next-wr 0) (equal next-rd 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-req-queue-clears-on-reset
    :svtv-spec-thmname fq468-layer-req-queue-clears-on-reset-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-req-queue-address-cell-0-algebra
    :svtv fq468-layer-req-queue-edge :svtv-spec fq468-layer-req-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (address-mem (4vec hi lo)) (address (4vec word-hi word-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-address-mem)
    :output-parts ((4vec-part-select 19 19 next-address-mem))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (<= count 2) (and (unsigned-byte-p 38 hi) (unsigned-byte-p 38 lo))
              (unsigned-byte-p 19 word-hi) (unsigned-byte-p 19 word-lo)
              (integerp (if (and (equal (fq468-q2-push count valid) 1) (equal wr 0))
                    (4vec word-hi word-lo)
                  (4vec-part-select 19 19 (4vec hi lo)))))
    :concl (equal (4vec-part-select 19 19 next-address-mem) (if (and (equal (fq468-q2-push count valid) 1) (equal wr 0))
                    (4vec word-hi word-lo)
                  (4vec-part-select 19 19 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-req-queue-address-cell-0
    :svtv-spec-thmname fq468-layer-req-queue-address-cell-0-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-req-queue-address-cell-1-algebra
    :svtv fq468-layer-req-queue-edge :svtv-spec fq468-layer-req-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count wr valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (address-mem (4vec hi lo)) (address (4vec word-hi word-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-address-mem)
    :output-parts ((4vec-part-select 0 19 next-address-mem))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (<= count 2) (and (unsigned-byte-p 38 hi) (unsigned-byte-p 38 lo))
              (unsigned-byte-p 19 word-hi) (unsigned-byte-p 19 word-lo)
              (integerp (if (and (equal (fq468-q2-push count valid) 1) (equal wr 1))
                    (4vec word-hi word-lo)
                  (4vec-part-select 0 19 (4vec hi lo)))))
    :concl (equal (4vec-part-select 0 19 next-address-mem) (if (and (equal (fq468-q2-push count valid) 1) (equal wr 1))
                    (4vec word-hi word-lo)
                  (4vec-part-select 0 19 (4vec hi lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-req-queue-address-cell-1
    :svtv-spec-thmname fq468-layer-req-queue-address-cell-1-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-layer-req-queue-address-head-algebra
    :svtv fq468-layer-req-queue-edge :svtv-spec fq468-layer-req-queue-spec
    :input-vars () :spec-override-vars ()
    :override-vars (rd)
    :override-var-bindings ((address-mem (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (address-out)
    :hyp (and (unsigned-byte-p 38 hi) (unsigned-byte-p 38 lo)
              (integerp (4vec-part-select (if (equal rd 0) 19 0) 19 (4vec hi lo))))
    :concl (equal address-out (4vec-part-select (if (equal rd 0) 19 0) 19 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-req-queue-address-head
    :svtv-spec-thmname fq468-layer-req-queue-address-head-algebra
    :eliminate-override-vars :all :rule-classes nil))
)
