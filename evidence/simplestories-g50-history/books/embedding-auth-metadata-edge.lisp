(in-package "SV")

(include-book "embedding-auth-service-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-metadata-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-metadata-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.head_valid_q" head-valid :cond hv-test :output head-valid-seen)
    ("u_machine.u_auth.head_word" head :cond head-test :output head-seen)
    ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_auth.response_source" source :cond source-test :output source-seen)
    ("u_machine.u_auth.response_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_auth.g_metadata.valid_q" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.g_metadata.data_q" data :cond data-test :output data-seen))
   :outputs
   (("u_machine.u_auth.g_metadata.address" address)
    ("u_machine.u_auth.metadata_read" read-metadata)
    ("u_machine.u_auth.metadata_response_ready" retire-metadata)
    ("u_machine.u_auth.response_fire" transfer)
    ("u_machine.u_auth.response_valid_o" response)
    ("u_machine.u_auth.response_data_o" response-data)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-metadata-data)
 (make-event
  '(def-svtv-refinement fq468-auth-metadata-edge fq468-auth-metadata-data
    :svtv-spec fq468-auth-metadata-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-metadata-address-algebra
    :svtv fq468-auth-metadata-edge :svtv-spec fq468-auth-metadata-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault head-valid head pending source ready valid)
    :unsigned-byte-hyps t :output-vars (address read-metadata retire-metadata)
    :hyp (and (<= 211920 head) (< head 214248))
    :concl (let* ((open (and (equal lock 1) (equal fault 0)))
                  (drain (and open (< 0 pending) (logbitp 2 source) (equal ready 1))))
             (and (equal address (- head 211920))
                  (equal retire-metadata (if drain 1 0))
                  (equal read-metadata
                         (if (and open (equal head-valid 1) (< pending 32)
                                  (or (equal valid 0) drain))
                             1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-metadata-head-selects-the-physical-rom-address-when-admitted
    :svtv-spec-thmname fq468-auth-metadata-address-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-metadata-response-algebra
    :svtv fq468-auth-metadata-edge :svtv-spec fq468-auth-metadata-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault pending source ready valid data)
    :unsigned-byte-hyps t :output-vars (response response-data transfer)
    :hyp (logbitp 2 source)
    :concl (let ((live (and (equal lock 1) (equal fault 0)
                            (< 0 pending) (equal valid 1))))
             (and (equal response (if live 1 0))
                  (equal response-data (if live (fq468-auth-expand-metadata 8 data) 0))
                  (equal transfer (if (and live (equal ready 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-metadata-owner-routes-the-expanded-rom-record
    :svtv-spec-thmname fq468-auth-metadata-response-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-metadata-route-and-service-observe-the-same-ports
  (let ((metadata (fq468-auth-metadata-edge-fsm-output-map))
        (service (fq468-auth-service-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'head-seen metadata)) (cadr (hons-get 'head-seen service)))
         (equal (cadr (hons-get 'response metadata)) (cadr (hons-get 'response service)))
         (equal (cadr (hons-get 'response-data metadata)) (cadr (hons-get 'response-data service)))
         (equal (cadr (hons-get 'ready-seen metadata)) (cadr (hons-get 'response-ready service)))))
  :hints (("Goal" :in-theory (enable fq468-auth-metadata-edge-fsm-output-map
                                    fq468-auth-service-edge-fsm-output-map)))
  :rule-classes nil)
