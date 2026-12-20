(in-package "SV")

(include-book "embedding-arbiter-route-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The arbiter reads the verified page service. The separate typed boundary
; serves KV traffic. The raw model CDC carries page fills to the shared DDR
; endpoint, below the verified page service.
(defsvtv$ fq468-auth-service-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.request_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_auth.request_valid_i" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.request_word_i" address :cond address-test :output address-seen)
    ("u_machine.u_auth.head_valid_q" head-valid :cond hv-test :output head-valid-seen)
    ("u_machine.u_auth.head_word" head :cond head-test :output head-seen)
    ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_auth.bank_verified" verified :cond verified-test :output verified-seen)
    ("u_machine.u_auth.bank_page" pages :cond pages-test :output pages-seen))
   :outputs
   (("u_machine.u_auth.cancel_i" cancel)
    ("u_machine.u_auth.request_ready_o" ready)
    ("u_machine.u_auth.request_fire" accepted)
    ("u_machine.u_auth.bank_read_valid" bank-read)
    ("u_machine.u_auth.response_valid_o" response)
    ("u_machine.u_auth.response_data_o" response-data)
    ("u_machine.u_auth.response_ready_i" response-ready)
    ("u_machine.model_rsp_fault" response-fault)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-service-data)
 (make-event
  '(def-svtv-refinement fq468-auth-service-edge fq468-auth-service-data
    :svtv-spec fq468-auth-service-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-live-request-algebra
    :svtv fq468-auth-service-edge :svtv-spec fq468-auth-service-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault count valid)
    :unsigned-byte-hyps t :output-vars (cancel ready accepted)
    :concl (let ((open (and (equal lock 1) (equal fault 0) (< count 64))))
             (and (equal cancel 0)
                  (equal ready (if open 1 0))
                  (equal accepted (if (and open (equal valid 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-accepts-a-model-request-when-locked-and-ready
    :svtv-spec-thmname fq468-auth-live-request-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-selected-bank-read-algebra
    :svtv fq468-auth-service-edge :svtv-spec fq468-auth-service-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault head-valid head pending verified pages)
    :unsigned-byte-hyps t :output-vars (bank-read)
    :concl (let* ((page (logtail 7 head))
                  (bank (loghead 2 page))
                  (saved-page (loghead 11 (logtail (* 11 (- 3 bank)) pages))))
             (equal bank-read
                    (if (and (equal lock 1) (equal fault 0) (equal head-valid 1)
                             (< pending 32)
                             (or (< head 211920) (<= 214248 head))
                             (logbitp bank verified) (equal page saved-page))
                        (ash 1 bank)
                      0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-only-the-verified-matching-bank-can-read-a-weight-word
    :svtv-spec-thmname fq468-auth-selected-bank-read-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-blocked-response-algebra
    :svtv fq468-auth-service-edge :svtv-spec fq468-auth-service-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault pending)
    :unsigned-byte-hyps t :output-vars (response response-data)
    :hyp (or (equal lock 0) (equal fault 1) (equal pending 0))
    :concl (and (equal response 0) (equal response-data 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-gates-model-responses-on-lock-fault-and-credit
    :svtv-spec-thmname fq468-auth-blocked-response-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-fault-port-algebra
    :svtv fq468-auth-service-edge :svtv-spec fq468-auth-service-spec
    :input-vars () :spec-override-vars () :override-vars (fault)
    :unsigned-byte-hyps t :output-vars (response-fault)
    :concl (equal response-fault fault)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-fault-reaches-the-model-response
    :svtv-spec-thmname fq468-auth-fault-port-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-auth-service-and-model-arbiter-pin-aliases
  (let ((auth (fq468-auth-service-edge-fsm-output-map))
        (arbiter (fq468-model-arbiter-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'valid-seen auth)) (cadr (hons-get 'private-request arbiter)))
         (equal (cadr (hons-get 'address-seen auth)) (cadr (hons-get 'private-address arbiter)))
         (equal (cadr (hons-get 'ready auth)) (cadr (hons-get 'private-ready-seen arbiter)))
         (equal (cadr (hons-get 'response auth)) (cadr (hons-get 'response-seen arbiter)))
         (equal (cadr (hons-get 'response-data auth)) (cadr (hons-get 'payload-seen arbiter)))
         (equal (cadr (hons-get 'response-ready auth)) (cadr (hons-get 'response-ready arbiter)))
         (equal (cadr (hons-get 'response-fault auth)) (cadr (hons-get 'fault-seen arbiter)))))
  :hints (("Goal" :in-theory (enable fq468-auth-service-edge-fsm-output-map
                                    fq468-model-arbiter-edge-fsm-output-map)))
  :rule-classes nil)
