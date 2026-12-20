(in-package "SV")

(include-book "embedding-auth-response-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-auth-bank-response-cell (bank data)
  (4vec-part-select (* 256 (- 3 bank)) 256 data))

(defsvtv$ fq468-auth-bank-route :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_auth.response_source" source :cond source-test :output source-seen)
    ("u_machine.u_auth.response_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_auth.bank_response_valid" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.bank_response_data" data :cond data-test :output data-seen))
   :outputs
   (("u_machine.u_auth.bank_response_ready" bank-ready)
    ("u_machine.u_auth.response_valid_o" response)
    ("u_machine.u_auth.response_data_o" response-data)
    ("u_machine.u_auth.response_fire" transfer)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-bank-route-data)
 (make-event
  '(def-svtv-refinement fq468-auth-bank-route fq468-auth-bank-route-data
    :svtv-spec fq468-auth-bank-route-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-bank-route-algebra
    :svtv fq468-auth-bank-route :svtv-spec fq468-auth-bank-route-spec
    :input-vars () :spec-override-vars () :override-vars (lock fault pending source ready valid)
    :override-var-bindings ((data (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (bank-ready response response-data transfer)
    :hyp (and (not (logbitp 2 source))
              (unsigned-byte-p 1024 hi) (unsigned-byte-p 1024 lo)
              (implies (logbitp source valid)
                       (integerp (fq468-auth-bank-response-cell source (4vec hi lo)))))
    :concl (let* ((open (and (equal lock 1) (equal fault 0) (< 0 pending)))
                  (live (and open (logbitp source valid))))
             (and (equal bank-ready (if (and open (equal ready 1)) (ash 1 source) 0))
                  (equal response (if live 1 0))
                  (equal response-data (if live (fq468-auth-bank-response-cell source (4vec hi lo)) 0))
                  (equal transfer (if (and live (equal ready 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-weight-response-tag-selects-the-returning-bank
    :svtv-spec-thmname fq468-auth-bank-route-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-bank-response-route-and-queue-observe-the-same-head-tag
  (let ((route (fq468-auth-bank-route-fsm-output-map))
        (tags (fq468-auth-response-source-edge-fsm-output-map))
        (service (fq468-auth-service-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'source-seen route)) (cadr (hons-get 'source tags)))
         (equal (cadr (hons-get 'response route)) (cadr (hons-get 'response service)))
         (equal (cadr (hons-get 'response-data route)) (cadr (hons-get 'response-data service)))
         (equal (cadr (hons-get 'ready-seen route)) (cadr (hons-get 'response-ready service)))))
  :hints (("Goal" :in-theory (enable fq468-auth-bank-route-fsm-output-map
                                    fq468-auth-response-source-edge-fsm-output-map
                                    fq468-auth-service-edge-fsm-output-map)))
  :rule-classes nil)
