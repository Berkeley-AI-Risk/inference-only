(in-package "SV")
(include-book "reset-counts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ z641-port-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst :hold 2) ("private_model_locked_i" locked :hold 2))
   :overrides
   (("u_machine.u_shared.u_backend.cmd_valid_q" bcmd :cond bcmd-test :output bcmd-seen)
    ("u_machine.u_shared.u_backend.kv_busy_q" bbusy :cond bbusy-test :output bbusy-seen)
    ("u_machine.u_shared.u_backend.kv_response_q" bret :cond bret-test :output bret-seen)
    ("u_machine.u_shared.kv_owner_q" sowner :cond sowner-test :output sowner-seen)
    ("u_machine.u_shared.kv_return_valid_q" sreturn :cond sreturn-test :output sreturn-seen)
    ("u_machine.kv_write_pending_q" wp :cond wp-test :output wp-seen)
    ("u_machine.u_boundary.app_boundary_i.state_q" astate :cond astate-test :output astate-seen)
    ("u_machine.u_boundary.app_boundary_i.offer_q" offer :cond offer-test :output offer-seen)
    ("u_machine.u_boundary.app_boundary_i.return_valid_q" aret :cond aret-test :output aret-seen)
    ("u_machine.u_shared.stop_q" stop :cond stop-test :output stop-seen)
    ("u_machine.u_shared.u_backend.fault_o" bfault :cond bfault-test :output bfault-seen)
    ("u_machine.u_boundary.app_boundary_i.fault_q" afault :cond afault-test :output afault-seen)
    ("u_machine.u_boundary.app_boundary_i.offer_reject_q" reject :cond reject-test :output reject-seen)
    ("u_machine.app_runtime_release_q" arun :cond arun-test :output arun-seen)
    ("u_machine.u_boundary.app_release_q" drun :cond drun-test :output drun-seen)
    ("u_machine.u_shared.u_backend.enabled" en :cond en-test :output en-seen)
    ("u_machine.u_shared.u_backend.failure" fail :cond fail-test :output fail-seen)
    ("u_machine.u_shared.frontend_fault" front :cond front-test :output front-seen)
    ("u_machine.u_shared.upstream_fault_i" sup :cond sup-test :output sup-seen)
    ("u_machine.u_shared.u_backend.raw_fire" fire :cond fire-test :output fire-seen)
    ("u_machine.u_shared.u_backend.cmd_write_q" bwr :cond bwr-test :output bwr-seen)
    ("u_machine.u_shared.u_backend.kv_fire" kvfire :cond kvfire-test :output kvfire-seen)
    ("u_machine.u_shared.u_backend.model_fire" modfire :cond modfire-test :output modfire-seen)
    ("u_machine.u_shared.u_backend.returning_kv" backtake :cond backtake-test :output backtake-seen)
    ("u_machine.u_shared.backend_kv_ready" bready :cond bready-test :output bready-seen)
    ("u_machine.u_shared.kv_admit" kvad :cond kvad-test :output kvad-seen)
    ("u_machine.u_shared.kv_retire" stx :cond stx-test :output stx-seen)
    ("u_machine.private_kv_req_write_o" inwrite :cond inwrite-test :output inwrite-seen)
    ("u_machine.private_kv_req_valid_o" inreq :cond inreq-test :output inreq-seen)
    ("u_machine.shared_kv_req_ready" inready :cond inready-test :output inready-seen)
    ("u_machine.u_boundary.req_fifo_m_valid" requestv :cond requestv-test :output requestv-seen)
    ("u_machine.u_boundary.app_boundary_i.endpoint_request_handshake" etake :cond etake-test :output etake-seen)
    ("u_machine.u_boundary.app_boundary_i.offer_write_q" ewrite :cond ewrite-test :output ewrite-seen)
    ("u_machine.u_boundary.app_boundary_i.endpoint_response_handshake" txapp :cond txapp-test :output txapp-seen)
    ("u_machine.u_boundary.app_boundary_i.rsp_ready_i" ardy :cond ardy-test :output ardy-seen)
    ("u_machine.u_boundary.app_boundary_i.terminal_fault_now" apbad :cond apbad-test :output apbad-seen)
    ("u_machine.u_boundary.app_boundary_i.endpoint_rsp_error_i" erbad :cond erbad-test :output erbad-seen)
    ("u_machine.u_boundary.app_boundary_i.upstream_fault_i" au :cond au-test :output au-seen)
    ("u_machine.u_boundary.app_boundary_i.unexpected_endpoint_response" unexp :cond unexp-test :output unexp-seen)
    ("u_machine.u_boundary.app_boundary_i.request_without_lock" nolock :cond nolock-test :output nolock-seen)
    ("u_machine.u_boundary.app_boundary_i.policy_fault_now" policy :cond policy-test :output policy-seen)
    ("u_machine.u_boundary.app_boundary_i.endpoint_padding_fault_now" pad :cond pad-test :output pad-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("app_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst-after))
   :outputs
   (("u_machine.u_shared.u_backend.cmd_valid_q" new-bcmd)
    ("u_machine.u_shared.u_backend.kv_busy_q" new-bbusy)
    ("u_machine.u_shared.u_backend.kv_response_q" new-bret)
    ("u_machine.u_shared.kv_owner_q" new-sowner)
    ("u_machine.u_shared.kv_return_valid_q" new-sreturn)
    ("u_machine.kv_write_pending_q" new-wp)
    ("u_machine.u_boundary.app_boundary_i.state_q" new-astate)
    ("u_machine.u_boundary.app_boundary_i.offer_q" new-offer)
    ("u_machine.u_boundary.app_boundary_i.return_valid_q" new-aret)
    ("u_machine.u_shared.stop_q" new-stop)
    ("u_machine.u_shared.u_backend.fault_o" new-bfault)
    ("u_machine.u_boundary.app_boundary_i.fault_q" new-afault)
    ("u_machine.u_boundary.app_boundary_i.offer_reject_q" new-reject)))))


; Nine obligations in flight. Command issue retires the command slot,
; but a K/V operation keeps its separate owner until the shared reply.
; Use interface events, local releases and the offered operation bit.
(defun z641-open (l ev)
  (b* (((list cmd busy ret own held wr waiting offered queued) l)
       ((list ua ud en & & & fire write kvfire modfire reply bready
              kvad stx inwrite inreq inready req etake ewrite txapp ardy & & & & & & & &) ev)
       (run (<= 4 ua))
       (service (and run (equal en 1)))
       (local-run (<= 4 ud))
       (send (and (equal ret 1) (equal bready 1)))
       (finish (and (equal waiting 1) (equal txapp 1)))
       (publish (and (equal waiting 0) (equal offered 1) (equal etake 1))))
    (list
     (cond ((not run) 0)
           ((and service (or (equal kvfire 1) (equal modfire 1))) 1)
           ((and service (equal fire 1)) 0) (t cmd))
     (cond ((not run) 0) ((and service (equal kvfire 1)) 1)
           ((and service send) 0) (t busy))
     (cond ((not run) 0)
           ((and service (or (equal reply 1) (and (equal fire 1) (equal write 1)))) 1)
           ((and service send) 0) (t ret))
     (cond ((or (not run) (equal stx 1)) 0) ((equal kvad 1) 1) (t own))
     (cond ((not run) 0) (send 1) ((equal stx 1) 0) (t held))
     (cond ((or (not run) (and (equal wr 1) (equal held 1))) 0)
           ((and (equal inreq 1) (equal inready 1) (equal inwrite 1)) 1) (t wr))
     (cond ((not local-run) 0) (finish 0)
           ((and publish (equal ewrite 0)) 1) (t waiting))
     (cond ((or (not local-run) publish) 0)
           ((and (equal waiting 0) (equal req 1) (equal queued 0)) 1)
           (t offered))
     (cond ((not local-run) 0) ((or finish (and publish (equal ewrite 1))) 1)
           ((equal ardy 1) 0) (t queued)))))

(defund z641-clean (ev)
  (b* (((list ua ud & fail front sup & & & & & &
              & & & & & & & & & & apbad erbad au unexp nolock policy pad locked) ev))
    (and (or (equal ua 0) (equal ua 1) (equal ua 3) (equal ua 7))
         (or (equal ud 0) (equal ud 1) (equal ud 3) (equal ud 7))
         (implies (< ua 4) (equal ud 0))
         (implies (<= 4 ua) (and (equal fail 0) (equal front 0) (equal sup 0)))
         (implies (<= 4 ud) (and (equal apbad 0) (equal erbad 0)
                                    (equal au 0) (equal unexp 0) (equal nolock 0)
                                    (equal policy 0) (equal pad 0) (equal locked 1))))))

(defund z641-empty () (list 0 0 0 0 0 0 0 0 0))
(defund z641-owned (l q)
  (b* (((list bcmd bbusy bret sowner sreturn wp astate offer aret stop bfault afault reject) q))
    (and (equal l (list bcmd bbusy bret sowner sreturn wp astate offer aret))
         (equal stop 0) (equal bfault 0) (equal afault 0) (equal reject 0))))

(encapsulate nil
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(def-svtv-data-export z641-port-data)
(make-event
 '(def-svtv-refinement z641-port-edge z641-port-data
    :svtv-spec z641-port-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm z641-port-reset-law
    :svtv z641-port-edge :svtv-spec z641-port-spec
    :input-vars (rst rst-after locked)
    :spec-override-vars ()
    :override-vars ()
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (new-bcmd new-bbusy new-bret new-sowner new-sreturn
             new-wp new-astate new-offer new-aret new-stop
             new-bfault new-afault new-reject)
    :hyp (and (equal rst 0) (equal rst-after 1)
              )
    :concl (z641-owned (z641-empty) (list new-bcmd new-bbusy new-bret new-sowner new-sreturn
             new-wp new-astate new-offer new-aret new-stop
             new-bfault new-afault new-reject))))
(make-event
 '(def-svtv-to-fsm-thm z641-port-reset-physical
    :svtv-spec-thmname z641-port-reset-law :eliminate-override-vars :all :rule-classes nil))
(make-event
 '(def-svtv-generalized-thm z641-port-law
    :svtv z641-port-edge :svtv-spec z641-port-spec
    :input-vars (rst rst-after locked)
    :spec-override-vars ()
    :override-vars (bcmd bbusy bret sowner sreturn
             wp astate offer aret stop
             bfault afault reject arun drun
             en fail front sup fire
             bwr kvfire modfire backtake bready
             kvad stx inwrite inreq inready
             requestv etake ewrite txapp ardy
             apbad erbad au unexp nolock
             policy pad)
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (new-bcmd new-bbusy new-bret new-sowner new-sreturn
             new-wp new-astate new-offer new-aret new-stop
             new-bfault new-afault new-reject)
    :hyp (and (equal rst 1) (equal rst-after 1)
              (z641-clean (list arun drun en fail front
             sup fire bwr kvfire modfire
             backtake bready kvad stx inwrite
             inreq inready requestv etake ewrite
             txapp ardy apbad erbad au
             unexp nolock policy pad locked))
              (z641-owned (list bcmd bbusy bret sowner sreturn
             wp astate offer aret) (list bcmd bbusy bret sowner sreturn
             wp astate offer aret stop
             bfault afault reject)))
    :concl (z641-owned (z641-open (list bcmd bbusy bret sowner sreturn
             wp astate offer aret) (list arun drun en fail front
             sup fire bwr kvfire modfire
             backtake bready kvad stx inwrite
             inreq inready requestv etake ewrite
             txapp ardy apbad erbad au
             unexp nolock policy pad locked)) (list new-bcmd new-bbusy new-bret new-sowner new-sreturn
             new-wp new-astate new-offer new-aret new-stop
             new-bfault new-afault new-reject))))
(make-event
 '(def-svtv-to-fsm-thm z641-port-physical
    :svtv-spec-thmname z641-port-law :eliminate-override-vars :all :rule-classes nil))
)

(make-event
 (b* ((svtv-data (svtv-data-set-design *g50-board-design* svtv-data))
      ((mv err svtv-data) (svtv-data-maybe-compute-flatten svtv-data))
      ((when err) (mv err nil state svtv-data))
      ((mv err names) (svtv-data-namemap->lhsmap
         '((reject . "u_machine.u_boundary.app_boundary_i.offer_reject_q")
           (en . "u_machine.u_shared.u_backend.enabled")
           (fail . "u_machine.u_shared.u_backend.failure")
           (front . "u_machine.u_shared.frontend_fault")
           (sup . "u_machine.u_shared.upstream_fault_i")
           (kvfire . "u_machine.u_shared.u_backend.kv_fire")
           (modfire . "u_machine.u_shared.u_backend.model_fire")
           (kvad . "u_machine.u_shared.kv_admit")
           (inwrite . "u_machine.private_kv_req_write_o")
           (inreq . "u_machine.private_kv_req_valid_o")
           (inready . "u_machine.shared_kv_req_ready")
           (etake . "u_machine.u_boundary.app_boundary_i.endpoint_request_handshake")
           (ewrite . "u_machine.u_boundary.app_boundary_i.offer_write_q")
           (ardy . "u_machine.u_boundary.app_boundary_i.rsp_ready_i")
           (apbad . "u_machine.u_boundary.app_boundary_i.terminal_fault_now")
           (erbad . "u_machine.u_boundary.app_boundary_i.endpoint_rsp_error_i")
           (au . "u_machine.u_boundary.app_boundary_i.upstream_fault_i")
           (unexp . "u_machine.u_boundary.app_boundary_i.unexpected_endpoint_response")
           (nolock . "u_machine.u_boundary.app_boundary_i.request_without_lock")
           (policy . "u_machine.u_boundary.app_boundary_i.policy_fault_now")
           (pad . "u_machine.u_boundary.app_boundary_i.endpoint_padding_fault_now")) svtv-data)))
   (mv err (list 'defconst '*z641-port-probes* (list 'quote names)) state svtv-data)))

(defund z641-port-pin (key phase outs)
  (lhs-eval-zx (cdr (hons-get key *z641-port-probes*)) (nth phase outs)))

(defund z641-port-clock (phase envs outs)
  (and (natp phase) (<= (+ phase 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval
         (z641-port-edge-fsm-constraints) (nthcdr phase envs) (nthcdr phase outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr phase envs)) '(nil nil nil))))

(defund z641-port-state (phase outs)
  (list (d491-pin 'bcmd phase outs)
        (d491-pin 'bbusy phase outs)
        (d491-pin 'bret phase outs)
        (d491-pin 'sowner phase outs)
        (d491-pin 'sreturn phase outs)
        (d491-pin 'wp phase outs)
        (d491-pin 'astate phase outs)
        (d491-pin 'offer phase outs)
        (d491-pin 'aret phase outs)
        (d491-pin 'stop phase outs)
        (d491-pin 'bfault phase outs)
        (d491-pin 'afault phase outs)
        (z641-port-pin 'reject phase outs)))

(defund z641-port-events (phase envs outs)
  (list (d491-pin 'arun phase outs)
        (d491-pin 'drun phase outs)
        (z641-port-pin 'en phase outs)
        (z641-port-pin 'fail phase outs)
        (z641-port-pin 'front phase outs)
        (z641-port-pin 'sup phase outs)
        (d491-pin 'fire phase outs)
        (d491-pin 'bwr phase outs)
        (z641-port-pin 'kvfire phase outs)
        (z641-port-pin 'modfire phase outs)
        (d491-pin 'backtake phase outs)
        (d491-pin 'bready phase outs)
        (z641-port-pin 'kvad phase outs)
        (d491-pin 'stx phase outs)
        (z641-port-pin 'inwrite phase outs)
        (z641-port-pin 'inreq phase outs)
        (z641-port-pin 'inready phase outs)
        (d491-pin 'requestv phase outs)
        (z641-port-pin 'etake phase outs)
        (z641-port-pin 'ewrite phase outs)
        (d491-pin 'txapp phase outs)
        (z641-port-pin 'ardy phase outs)
        (z641-port-pin 'apbad phase outs)
        (z641-port-pin 'erbad phase outs)
        (z641-port-pin 'au phase outs)
        (z641-port-pin 'unexp phase outs)
        (z641-port-pin 'nolock phase outs)
        (z641-port-pin 'policy phase outs)
        (z641-port-pin 'pad phase outs)
        (d491-pin 'locked phase envs)))

(defund z641-port-digital (phase envs outs)
  (and (unsigned-byte-p 1 (d491-pin 'locked phase envs))
       (unsigned-byte-p 1 (d491-pin 'bcmd phase outs))
       (unsigned-byte-p 1 (d491-pin 'bbusy phase outs))
       (unsigned-byte-p 1 (d491-pin 'bret phase outs))
       (unsigned-byte-p 1 (d491-pin 'sowner phase outs))
       (unsigned-byte-p 1 (d491-pin 'sreturn phase outs))
       (unsigned-byte-p 1 (d491-pin 'wp phase outs))
       (unsigned-byte-p 1 (d491-pin 'astate phase outs))
       (unsigned-byte-p 1 (d491-pin 'offer phase outs))
       (unsigned-byte-p 1 (d491-pin 'aret phase outs))
       (unsigned-byte-p 1 (d491-pin 'stop phase outs))
       (unsigned-byte-p 1 (d491-pin 'bfault phase outs))
       (unsigned-byte-p 1 (d491-pin 'afault phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'reject phase outs))
       (unsigned-byte-p 3 (d491-pin 'arun phase outs))
       (unsigned-byte-p 3 (d491-pin 'drun phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'en phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'fail phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'front phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'sup phase outs))
       (unsigned-byte-p 1 (d491-pin 'fire phase outs))
       (unsigned-byte-p 1 (d491-pin 'bwr phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'kvfire phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'modfire phase outs))
       (unsigned-byte-p 1 (d491-pin 'backtake phase outs))
       (unsigned-byte-p 1 (d491-pin 'bready phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'kvad phase outs))
       (unsigned-byte-p 1 (d491-pin 'stx phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'inwrite phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'inreq phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'inready phase outs))
       (unsigned-byte-p 1 (d491-pin 'requestv phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'etake phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'ewrite phase outs))
       (unsigned-byte-p 1 (d491-pin 'txapp phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'ardy phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'apbad phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'erbad phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'au phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'unexp phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'nolock phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'policy phase outs))
       (unsigned-byte-p 1 (z641-port-pin 'pad phase outs))))

(in-theory (disable fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                    z641-port-edge-fsm-constraints svex-envlists-ovtestsimilar
                    lhprobe-constraintlist-overridemux-eval unsigned-byte-p))

(defund z641-port-start (envs outs)
  (and (z641-port-clock 0 envs outs)
       (unsigned-byte-p 1 (d491-pin 'locked 0 envs))
       (equal (d491-pin 'rst 0 envs) 0)
       (equal (d491-pin 'rst 2 envs) 1)))

(defund z641-service (phase envs outs)
  (and (z641-port-clock phase envs outs)
       (z641-port-digital phase envs outs)
       (equal (d491-pin 'rst phase envs) 1)
       (equal (d491-pin 'rst (+ 2 phase) envs) 1)
       (z641-clean (z641-port-events phase envs outs))))

(defthm z641-port-reset
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (z641-port-start envs outs)
             (z641-owned (z641-empty) (z641-port-state 2 outs))))
  :hints (("Goal" :use ((:instance z641-port-reset-physical (base-cycle 0) (base-cycle+2 2)))
                  :in-theory (enable z641-port-start z641-port-clock z641-port-state
                                     z641-port-pin d491-pin)))
  :rule-classes nil)

(in-theory (disable z641-open))
(defthm z641-port-step
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (ev (z641-port-events phase envs outs)))
    (implies (and (z641-service phase envs outs)
                  (z641-owned l (z641-port-state phase outs)))
             (z641-owned (z641-open l ev) (z641-port-state (+ 2 phase) outs))))
  :hints (("Goal"
           :use ((:instance z641-port-physical (base-cycle phase) (base-cycle+2 (+ 2 phase))))
           :in-theory (enable z641-port-clock z641-port-digital z641-service z641-owned
                              z641-port-pin d491-pin z641-port-state z641-port-events)
           :do-not '(preprocess) :do-not-induct t))
  :rule-classes nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun z641-requests (n envs outs)
  (if (zp n) (z641-empty)
    (z641-open (z641-requests (1- n) envs outs)
               (z641-port-events (z641-time (1- n)) envs outs))))

(defun z641-private-history (n envs outs)
  (if (zp n) (z641-port-start envs outs)
    (and (z641-private-history (1- n) envs outs)
         (z641-service (z641-time (1- n)) envs outs))))

(defthm z641-ownership-from-reset
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (z641-private-history n envs outs))
             (z641-owned (z641-requests n envs outs)
                         (z641-port-state (z641-time n) outs))))
  :hints (("Goal" :induct (z641-private-history n envs
                              (fsm-eval envs initst (g50-candidate-board-fsm))))
          ("Subgoal *1/1" :use (z641-port-reset))
          ("Subgoal *1/2"
           :use ((:instance z641-port-step
                  (phase (z641-time (1- n)))
                  (l (z641-requests (1- n) envs
                                  (fsm-eval envs initst (g50-candidate-board-fsm))))))))
  :rule-classes nil)
