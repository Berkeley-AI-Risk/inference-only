(in-package "SV")

(include-book "embedding-auth-service-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-ddr-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.dma_state_q" phase :cond phase-test :output phase-seen)
    ("u_machine.u_auth.fill_page_q" page :cond page-test :output page-seen)
    ("u_machine.u_auth.page_words_q" size :cond size-test :output size-seen)
    ("u_machine.u_auth.issued_q" issued :cond issued-test :output issued-seen)
    ("u_machine.u_auth.received_q" received :cond received-test :output received-seen)
    ("u_machine.u_auth.bank_fill_ready" bank-ready :cond bank-ready-test :output bank-ready-seen)
    ("u_machine.u_auth.ddr_request_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_auth.ddr_response_valid_i" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.ddr_response_error_i" error :cond error-test :output error-seen))
   :outputs
   (("u_machine.u_auth.ddr_request_valid_o" request)
    ("u_machine.u_auth.ddr_request_word_o" address)
    ("u_machine.u_auth.ddr_request_fire" issue)
    ("u_machine.u_auth.ddr_response_fire" receive)
    ("u_machine.u_auth.bank_fill_valid" fill-valid)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-ddr-edge-data)
 (make-event
  '(def-svtv-refinement fq468-auth-ddr-edge fq468-auth-ddr-edge-data
    :svtv-spec fq468-auth-ddr-edge-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-auth-ddr-transfer-algebra
    :svtv fq468-auth-ddr-edge :svtv-spec fq468-auth-ddr-edge-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault phase page size issued received bank-ready ready valid error)
    :output-vars (request address issue receive fill-valid) :unsigned-byte-hyps t
    :hyp (and (<= received issued) (<= issued size) (<= size 128) (< page 1774))
    :concl
    (let* ((enabled (and (equal lock 1) (equal fault 0) (equal phase 4)))
           (bank (loghead 2 page))
           (offer (and enabled (< issued size) (< (- issued received) 32)))
           (take (and enabled (< received issued) (equal error 0)
                      (logbitp bank bank-ready) (equal valid 1))))
      (and (equal request (if offer 1 0))
           (equal address (if offer (+ (* 128 page) issued) 0))
           (equal issue (if (and offer (equal ready 1)) 1 0))
           (equal receive (if take 1 0))
           (equal fill-valid (if take (ash 1 bank) 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-ddr-fill-issues-in-page-order-and-selects-its-bank
    :svtv-spec-thmname fq468-auth-ddr-transfer-algebra
    :eliminate-override-vars :all :rule-classes nil)))
