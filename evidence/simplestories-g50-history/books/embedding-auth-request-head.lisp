(in-package "SV")

(include-book "embedding-auth-service-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-auth-request-cell (pointer fifo)
  (4vec-part-select (* 18 (- 63 pointer)) 18 fifo))

(defsvtv$ fq468-auth-request-head :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.request_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_auth.request_read_q" pointer :cond pointer-test :output pointer-seen)
    ("u_machine.u_auth.request_fifo" fifo :cond fifo-test :output fifo-seen)
    ("u_machine.u_auth.head_valid_q" head-valid :cond hv-test :output head-valid-seen)
    ("u_machine.u_auth.head_word" head :cond head-test :output head-seen))
   :outputs
   (("u_machine.u_auth.head_load" load-head)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_auth.head_word" next-head)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-request-head-data)
 (make-event
  '(def-svtv-refinement fq468-auth-request-head fq468-auth-request-head-data
    :svtv-spec fq468-auth-request-head-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-request-head-load-algebra
    :svtv fq468-auth-request-head :svtv-spec fq468-auth-request-head-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault count head-valid)
    :unsigned-byte-hyps t :output-vars (load-head)
    :concl (equal load-head (if (and (equal lock 1) (equal fault 0)
                                      (< 0 count) (equal head-valid 0)) 1 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-loads-only-a-pending-request-into-an-empty-head
    :svtv-spec-thmname fq468-auth-request-head-load-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-request-address-capture-algebra
    :svtv fq468-auth-request-head :svtv-spec fq468-auth-request-head-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count pointer)
    :override-var-bindings ((lock 1) (fault 0) (head-valid 0) (fifo (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-head)
    :hyp (and (< 0 count) (unsigned-byte-p 1152 hi) (unsigned-byte-p 1152 lo)
              (integerp (fq468-auth-request-cell pointer (4vec hi lo))))
    :concl (equal next-head (fq468-auth-request-cell pointer (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-head-captures-the-address-at-the-physical-read-pointer
    :svtv-spec-thmname fq468-auth-request-address-capture-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-request-head-hold-algebra
    :svtv fq468-auth-request-head :svtv-spec fq468-auth-request-head-spec
    :input-vars () :spec-override-vars ()
    :override-vars (lock fault count head-valid head)
    :unsigned-byte-hyps t :output-vars (next-head)
    :hyp (or (equal lock 0) (equal fault 1) (equal count 0) (equal head-valid 1))
    :concl (equal next-head head)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-registered-request-address-holds-without-a-head-load
    :svtv-spec-thmname fq468-auth-request-head-hold-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-auth-head-is-the-address-observed-by-bank-and-metadata-decode
  (let ((head (fq468-auth-request-head-fsm-output-map))
        (service (fq468-auth-service-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'head-seen head)) (cadr (hons-get 'head-seen service)))
         (equal (cadr (hons-get 'head-valid-seen head)) (cadr (hons-get 'head-valid-seen service)))
         (equal (cadr (hons-get 'next-head head)) (cadr (hons-get 'head-seen service)))))
  :hints (("Goal" :in-theory (enable fq468-auth-request-head-fsm-output-map
                                    fq468-auth-service-edge-fsm-output-map)))
  :rule-classes nil)
