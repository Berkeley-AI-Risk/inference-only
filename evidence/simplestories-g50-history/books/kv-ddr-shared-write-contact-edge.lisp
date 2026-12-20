(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-kv-ddr-shared-write-contact-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("app_clk_i" 0))
   :overrides
   (("u_machine.u_shared.kv_req_valid_i" valid :cond valid-c :output valid-seen)
    ("u_machine.u_shared.admit_enabled" enabled :cond enabled-c :output enabled-seen)
    ("u_machine.u_shared.kv_owner_q" owner :cond owner-c :output owner-seen)
    ("u_machine.u_shared.u_kv_admission.count_q" count :cond count-c :output count-seen)
    ("u_machine.u_shared.fault_o" fault :cond fault-c :output fault-seen)
    ("u_machine.u_shared.kv_backend_ready" backend-ready :cond ready-c :output ready-seen))
   :outputs
   (("u_machine.u_shared.kv_admit" admitted)
    ("u_machine.u_shared.u_kv_admission.in_valid_i" queue-valid)
    ("u_machine.u_shared.u_kv_admission.push" push)
    ("u_machine.u_shared.u_kv_admission.pop" pop)
    ("u_machine.u_shared.u_backend.kv_fire" backend-take)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-write-contact-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-write-contact-ports fq468-kv-ddr-shared-write-contact-data
     :svtv-spec fq468-kv-ddr-shared-write-contact-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-write-contact-algebra
     :svtv fq468-kv-ddr-shared-write-contact-ports :svtv-spec fq468-kv-ddr-shared-write-contact-spec
     :input-vars () :spec-override-vars () :override-vars (valid enabled owner count fault backend-ready)
     :unsigned-byte-hyps t :output-vars (admitted queue-valid push pop backend-take)
     :concl
     (let* ((offer (and (equal valid 1) (equal enabled 1) (equal owner 0)))
            (admit (if (and offer (not (equal count 2))) 1 0))
            (issue (if (and (not (equal count 0)) (equal fault 0) (equal backend-ready 1)) 1 0)))
       (and (equal queue-valid (if offer 1 0))
            (equal admitted admit) (equal push admit) (equal pop issue) (equal backend-take issue)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-queue-contacts-are-the-app-admission-and-backend-take
     :svtv-spec-thmname fq468-kv-ddr-shared-write-contact-algebra
     :eliminate-override-vars :all :rule-classes nil)))
