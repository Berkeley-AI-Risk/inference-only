(in-package "SV")
(include-book "read-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))


(defsvtv$ z641-label-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst :hold 2))
   :outputs (("u_machine.u_kv_integrity.m_rd_shadow" g-addr)
             ("u_machine.u_kv_integrity.m_rd_word" g-row)
             ("u_machine.u_machine.shell_busy" u-busy)
             ("u_machine.u_machine.layer_busy" u-layer)
             ("u_fixed_uart.out_ready_o" uartready)
             ("u_machine.u_machine.u_token_shell.private_layer_result_ready_o" shready))
   :overrides
   (("u_machine.u_kv_integrity.layer_q" layer :cond layer-test :output layer-seen)
    ("u_machine.u_kv_integrity.page_q" page :cond page-test :output page-seen)
    ("u_machine.u_kv_integrity.group_head_q" groupbit :cond groupbit-test :output groupbit-seen)
    ("u_machine.u_kv_integrity.role_q" role :cond role-test :output role-seen)
    ("u_machine.u_kv_integrity.scan_position_q" scan :cond scan-test :output scan-seen)
    ("u_machine.u_kv_integrity.scan_group_word_q" wscan :cond wscan-test :output wscan-seen)
    ("u_machine.u_kv_integrity.state_q" gstate :cond gstate-test :output gstate-seen)
    ("u_machine.u_shared.u_backend.cmd_valid_q" bcmd :cond bcmd-test :output bcmd-seen)
    ("u_machine.u_shared.u_backend.kv_busy_q" bbusy :cond bbusy-test :output bbusy-seen)
    ("u_machine.u_shared.stop_q" stop :cond stop-test :output stop-seen)
    ("u_machine.u_shared.u_backend.fault_o" bfault :cond bfault-test :output bfault-seen)
    ("u_machine.u_shared.kv_queue_valid" kvq :cond kvq-test :output kvq-seen)
    ("u_machine.u_shared.model_queue_valid" modelq :cond modelq-test :output modelq-seen)
    ("u_machine.u_shared.kv_queue_word" kw :cond kw-test :output kw-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.state_q" tstate :cond tstate-test :output tstate-seen)
    ("u_fixed_uart.state_q" u-state :cond u-state-test :output u-state-seen)
    ("u_machine.u_machine.u_token_shell.state_q" sh :cond sh-test :output sh-seen)
    ("u_machine.u_machine.u_token_shell.fail_q" shfail :cond shfail-test :output shfail-seen)
    ("u_machine.u_machine.u_token_shell.child_fault" shchild :cond shchild-test :output shchild-seen)
    ("u_machine.u_machine.u_token_shell.upstream_fault_i" shup :cond shup-test :output shup-seen)
    ("u_machine.u_machine.u_token_shell.clear_i" shclr :cond shclr-test :output shclr-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("app_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst-after))
   :outputs
   (("u_machine.u_kv_integrity.m_rd_shadow" new-addr)
    ("u_machine.u_kv_integrity.m_rd_word" new-row)
    ("private_endpoint_req_word_address_o" next-raw)))))



(encapsulate nil

(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(def-svtv-data-export z641-label-data)
(make-event
 '(def-svtv-refinement z641-label-edge z641-label-data
    :svtv-spec z641-label-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

(make-event
 '(def-svtv-generalized-thm z641-label-law
    :svtv z641-label-edge :svtv-spec z641-label-spec
    :input-vars (rst rst-after)
    :spec-override-vars ()
    :override-vars (layer page groupbit role scan wscan gstate)
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (g-addr g-row new-addr new-row)
    :hyp (and (equal rst 1) (equal rst-after 1)
              (or (equal gstate 5) (equal gstate 6)))
    :concl (and (equal new-addr g-addr) (equal new-row g-row))))
(make-event
 '(def-svtv-to-fsm-thm z641-label-physical
    :svtv-spec-thmname z641-label-law :eliminate-override-vars :all :rule-classes nil))
(make-event
 '(def-svtv-generalized-thm z641-label-capture-law
    :svtv z641-label-edge :svtv-spec z641-label-spec
    :input-vars (rst rst-after)
    :spec-override-vars ()
    :override-vars (bcmd bbusy stop bfault kvq modelq kw)
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (next-raw)
    :hyp (and (equal rst 1) (equal rst-after 1)
              (equal bcmd 0) (equal bbusy 0) (equal stop 0) (equal bfault 0) (equal kvq 1) (equal modelq 0))
    :concl (equal next-raw kw)))
(make-event
 '(def-svtv-to-fsm-thm z641-label-capture-physical
    :svtv-spec-thmname z641-label-capture-law :eliminate-override-vars :all :rule-classes nil))
(make-event
 '(def-svtv-generalized-thm z641-label-live-law
    :svtv z641-label-edge :svtv-spec z641-label-spec
    :input-vars (rst rst-after)
    :spec-override-vars ()
    :override-vars (tstate u-state sh shfail shchild shup shclr)
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (u-busy u-layer uartready shready)
    :hyp (and (equal rst 1) (equal rst-after 1)
              (or (equal tstate 3) (equal tstate 5) (equal tstate 14)))
    :concl (implies (and (equal uartready 1) (equal shready 1))
                    (and (equal u-state 2) (equal u-busy 1) (equal u-layer 1)))))
(make-event
 '(def-svtv-to-fsm-thm z641-label-live-physical
    :svtv-spec-thmname z641-label-live-law :eliminate-override-vars :all :rule-classes nil))

)


(make-event
 (b* ((svtv-data (svtv-data-set-design *g50-board-design* svtv-data))
      ((mv err svtv-data) (svtv-data-maybe-compute-flatten svtv-data))
      ((when err) (mv err nil state svtv-data))
      ((mv err names) (svtv-data-namemap->lhsmap
         '((layer . "u_machine.u_kv_integrity.layer_q")
           (page . "u_machine.u_kv_integrity.page_q")
           (groupbit . "u_machine.u_kv_integrity.group_head_q")
           (role . "u_machine.u_kv_integrity.role_q")
           (scan . "u_machine.u_kv_integrity.scan_position_q")
           (wscan . "u_machine.u_kv_integrity.scan_group_word_q")
           (greset . "u_machine.u_kv_integrity.reset_n")
           (kw . "u_machine.u_shared.kv_queue_word")
           (sh . "u_machine.u_machine.u_token_shell.state_q")
           (shfail . "u_machine.u_machine.u_token_shell.fail_q")
           (shchild . "u_machine.u_machine.u_token_shell.child_fault")
           (shup . "u_machine.u_machine.u_token_shell.upstream_fault_i")
           (shclr . "u_machine.u_machine.u_token_shell.clear_i")
           (g-addr . "u_machine.u_kv_integrity.m_rd_shadow")
           (g-row . "u_machine.u_kv_integrity.m_rd_word")
           (u-busy . "u_machine.u_machine.shell_busy")
           (u-layer . "u_machine.u_machine.layer_busy")
           (uartready . "u_fixed_uart.out_ready_o")
           (shready . "u_machine.u_machine.u_token_shell.private_layer_result_ready_o")) svtv-data)))
   (mv err (list 'defconst '*z641-label-probes* (list 'quote names)) state svtv-data)))

(defund z641-label-pin (key phase outs)
  (lhs-eval-zx (cdr (hons-get key *z641-label-probes*)) (nth phase outs)))

(defund z641-label-clock (phase envs outs)
  (and (natp phase) (<= (+ phase 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval
         (z641-label-edge-fsm-constraints) (nthcdr phase envs) (nthcdr phase outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr phase envs)) '(nil nil nil))))


(in-theory (disable fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                    z641-label-edge-fsm-constraints svex-envlists-ovtestsimilar
                    lhprobe-constraintlist-overridemux-eval unsigned-byte-p))

; These lemmas use the same board and clock indices as the launch.
(defund z641-label-edgep (phase envs outs)
  (and (z641-label-clock phase envs outs)
       (equal (d491-pin 'rst phase envs) 1)
       (equal (d491-pin 'rst (+ 2 phase) envs) 1)))

; The guard's reset_n aliases the top-level reset_n_i input. The low
; and subsequent low samples are checked by Z641-LABEL-EDGEP in ENVS.
; Reading this alias from FSM outputs instead would always yield X.
(assert-event (equal (cdr (hons-get 'greset *z641-label-probes*))
                     (cdr (hons-get 'rst *d491-probes*))))
(assert-event (equal (cdr (hons-get 'greset *z641-label-probes*)) '("reset_n_i")))
(assert-event (not (hons-get "reset_n_i" (fsm->values (g50-candidate-board-fsm)))))

(defund z641-scan (phase envs outs)
  (and (z641-label-edgep phase envs outs)
       (unsigned-byte-p 3 (z641-label-pin 'layer phase outs))
       (unsigned-byte-p 7 (z641-label-pin 'page phase outs))
       (unsigned-byte-p 1 (z641-label-pin 'groupbit phase outs))
       (unsigned-byte-p 1 (z641-label-pin 'role phase outs))
       (unsigned-byte-p 4 (z641-label-pin 'scan phase outs))
       (unsigned-byte-p 3 (z641-label-pin 'wscan phase outs))))

(defund z641-offer (addr phase envs outs)
  (and (z641-label-edgep phase envs outs)
       (unsigned-byte-p 19 addr)
       (equal (z641-label-pin 'kw phase outs) addr)
       (equal (d491-pin 'kvq phase outs) 1)
       (equal (d491-pin 'modelq phase outs) 0)))

(defund z641-receptive (phase envs outs)
  (and (z641-label-edgep phase envs outs)
       (unsigned-byte-p 3 (d491-pin 'u-state phase outs))
       (unsigned-byte-p 5 (z641-label-pin 'sh phase outs))
       (unsigned-byte-p 1 (z641-label-pin 'shfail phase outs))
       (unsigned-byte-p 1 (z641-label-pin 'shchild phase outs))
       (unsigned-byte-p 1 (z641-label-pin 'shup phase outs))
       (unsigned-byte-p 1 (z641-label-pin 'shclr phase outs))
       (equal (z641-label-pin 'uartready phase outs) 1)
       (equal (z641-label-pin 'shready phase outs) 1)))

(defund z641-label (addr row phase outs)
  (and (equal (d491-pin 'g-addr phase outs) addr)
       (equal (d491-pin 'g-row phase outs) row)))

(defthm z641-guard-holds-label
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (z641-scan phase envs outs)
                  (or (equal (d491-pin 'gstate phase outs) 5)
                      (equal (d491-pin 'gstate phase outs) 6))
                  (z641-label addr row phase outs))
             (z641-label addr row (+ 2 phase) outs)))
  :hints (("Goal" :use ((:instance z641-label-physical
                          (base-cycle phase) (base-cycle+2 (+ 2 phase))))
                  :in-theory (enable d491-pin z641-label-pin z641-scan z641-label
                                     z641-label-edgep z641-label-clock unsigned-byte-p)))
  :rule-classes nil)

(defthm z641-backend-captures-address
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (z641-offer addr phase envs outs)
                  (equal (d491-pin 'bcmd phase outs) 0)
                  (equal (d491-pin 'bbusy phase outs) 0)
                  (equal (d491-pin 'bfault phase outs) 0)
                  (equal (d491-pin 'stop phase outs) 0))
             (equal (d491-pin 'u-addr (+ 2 phase) outs) addr)))
  :hints (("Goal" :use ((:instance z641-label-capture-physical
                          (base-cycle phase) (base-cycle+2 (+ 2 phase))))
                  :in-theory (enable d491-pin z641-label-pin z641-offer
                                     z641-label-edgep z641-label-clock unsigned-byte-p)))
  :rule-classes nil)

(defthm z641-step-live
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (z641-receptive phase envs outs)
                  (or (equal (d491-pin 'tstate phase outs) 3)
                      (equal (d491-pin 'tstate phase outs) 5)
                      (equal (d491-pin 'tstate phase outs) 14)))
             (and (equal (d491-pin 'u-state phase outs) 2)
                  (equal (d491-pin 'u-busy phase outs) 1)
                  (equal (d491-pin 'u-layer phase outs) 1))))
  :hints (("Goal" :use ((:instance z641-label-live-physical
                          (base-cycle phase) (base-cycle+2 (+ 2 phase))))
                  :in-theory (enable d491-pin z641-label-pin z641-receptive
                                     z641-label-edgep z641-label-clock unsigned-byte-p)))
  :rule-classes nil)

(defthm z641-controller-facts
  (implies (and (natp p) (<= 2 p) (z641-at p epoch ptr row phase outs))
           (and (or (equal (d491-pin 'gstate phase outs) 5)
                    (equal (d491-pin 'gstate phase outs) 6))
                (or (equal (d491-pin 'tstate phase outs) 3)
                    (equal (d491-pin 'tstate phase outs) 5)
                    (equal (d491-pin 'tstate phase outs) 14))
                (implies (equal p 2) (equal (d491-pin 'outstanding phase outs) 0))
                (implies (equal p 8)
                         (and (equal (d491-pin 'bcmd phase outs) 0)
                              (equal (d491-pin 'bbusy phase outs) 0)
                              (equal (d491-pin 'bfault phase outs) 0)
                              (equal (d491-pin 'stop phase outs) 0)))))
  :hints (("Goal" :in-theory (enable z641-route z641-at z641-count-state
                                      z641-launch-state z641-port-state nth d491-b)
                   :do-not-induct t))
  :rule-classes nil)

; Project precisely the slots needed by D491-INV at the issue edge.

(local (include-book "centaur/misc/beta-reduce-full" :dir :system))
(local (include-book "centaur/fgl/interp" :dir :system))
; Avoid re-expanding the long LET* chain introduced by the list binder.
; The proof below checks equality of beta-normal forms against an
; existing theorem or definition, with the evaluator from FGL.
(local (defthm z641-beta
  (implies (pseudo-termp x)
           (equal (fgl::fgl-ev (acl2::beta-reduce-full x) a)
                  (fgl::fgl-ev x a)))
  :hints (("Goal"
           :use ((:instance (:functional-instance acl2::beta-reduce-full-correct
                    (acl2::beta-eval fgl::fgl-ev)
                    (acl2::beta-eval-list fgl::fgl-ev-list)) (acl2::x x) (acl2::a a)))
           :in-theory (enable fgl::fgl-ev-of-fncall-args fgl::fgl-ev-of-bad-fncall
                              fgl::fgl-ev-of-nonsymbol-atom)))))

(local (defun z641-beta-cp (cl name state)
  (declare (xargs :stobjs state :guard (pseudo-term-listp cl)))
  (if (and (symbolp name) (consp cl) (null (cdr cl))
           (pseudo-termp (acl2::meta-extract-formula name state))
           (equal (acl2::beta-reduce-full (car cl))
                  (acl2::beta-reduce-full (acl2::meta-extract-formula name state))))
      (value nil)
    (value (list cl)))))

(local (defthm z641-beta-cp-correct
  (implies (and (pseudo-term-listp cl) (alistp a)
                (fgl::fgl-ev-meta-extract-global-facts)
                (fgl::fgl-ev (acl2::conjoin-clauses (acl2::clauses-result
                                 (z641-beta-cp cl name state))) a))
           (fgl::fgl-ev (acl2::disjoin cl) a))
  :hints (("Goal"
           :use ((:instance z641-beta (x (car cl)))
                 (:instance z641-beta (x (acl2::meta-extract-formula name state))))
           :in-theory (disable z641-beta acl2::beta-reduce-full)))
  :rule-classes :clause-processor))

(make-event
 (value (list 'local
              (list 'defthmd 'z641-flat
                    (acl2::beta-reduce-full (acl2::meta-extract-formula 'd491-inv state))
                    :hints '(("Goal" :clause-processor
                              (z641-beta-cp acl2::clause 'd491-inv state)))))))

(local
 (defthm z641-waiting-slots
  (implies (z641-route 9 epoch ptr row
             (list arun crun drun mrun bhead
             btail bcount bnon bspace outstanding
             dep seen pending drain wb
             wg wf rb rg rsone
             rstwo wsone wstwo mv)
             (list bcmd bbusy bret sowner sreturn
             wp astate offer aret stop
             bfault afault reject)
             (list bkv bwr btime dfault stallr
             stallw stallm atype aep arow
             gstate gowner gabort gtime gvalid
             gfault cstate cabort tstate ttime
             tfault okind oepoch orow owrite))
           (d491-inv 0 epoch ptr row word 6 0 ttime
             (list arun wp sowner sreturn serr
             sdata stop bcmd bkv bwr
             bbusy bret bdata bhead btail
             bcount bnon bspace owners btime
             bfault crun drun dfault stallr
             stallw stallm pending drain seen
             dep outstanding astate atype aep
             arow offer aret akind aepoch
             aerr aisdata adata afault wb
             wg wf rb rg rsone
             rstwo wsone wstwo mem mv
             md gstate gowner gabort gtime
             gvalid gprefix gpop gfault mrun
             cstate cabort cpend cerror cprefix
             tstate ttime tcap tfault)))
  :hints (("Goal" :in-theory (enable z641-route nth d491-b z641-flat)
                  :do-not-induct t))
  :rule-classes nil))

(defthm z641-waiting-at-raw-command
  (implies (z641-at 9 epoch ptr row phase outs)
           (d491-inv 0 epoch ptr row word 6 0 (d491-pin 'ttime phase outs)
                      (d491-state-at 0 ptr phase outs)))
  :hints (("Goal" :use ((:instance z641-waiting-slots
                    (arun (d491-pin 'arun phase outs))
                    (wp (d491-pin 'wp phase outs))
                    (sowner (d491-pin 'sowner phase outs))
                    (sreturn (d491-pin 'sreturn phase outs))
                    (serr (d491-pin 'serr phase outs))
                    (sdata (4vec-part-select 0 (d491-width 0 4 4 256) (d491-pin 'sdata phase outs)))
                    (stop (d491-pin 'stop phase outs))
                    (bcmd (d491-pin 'bcmd phase outs))
                    (bkv (d491-pin 'bkv phase outs))
                    (bwr (d491-pin 'bwr phase outs))
                    (bbusy (d491-pin 'bbusy phase outs))
                    (bret (d491-pin 'bret phase outs))
                    (bdata (4vec-part-select 0 (d491-width 0 3 3 256) (d491-pin 'bdata phase outs)))
                    (bhead (d491-pin 'bhead phase outs))
                    (btail (d491-pin 'btail phase outs))
                    (bcount (d491-pin 'bcount phase outs))
                    (bnon (d491-pin 'bnon phase outs))
                    (bspace (d491-pin 'bspace phase outs))
                    (owners (4vec-part-select (4vec->lower (d491-pin 'bhead phase outs)) (d491-width 0 1 2 1) (d491-pin 'owners phase outs)))
                    (btime (d491-pin 'btime phase outs))
                    (bfault (d491-pin 'bfault phase outs))
                    (crun (d491-pin 'crun phase outs))
                    (drun (d491-pin 'drun phase outs))
                    (dfault (d491-pin 'dfault phase outs))
                    (stallr (d491-pin 'stallr phase outs))
                    (stallw (d491-pin 'stallw phase outs))
                    (stallm (d491-pin 'stallm phase outs))
                    (pending (d491-pin 'pending phase outs))
                    (drain (d491-pin 'drain phase outs))
                    (seen (d491-pin 'seen phase outs))
                    (dep (d491-pin 'dep phase outs))
                    (outstanding (d491-pin 'outstanding phase outs))
                    (astate (d491-pin 'astate phase outs))
                    (atype (d491-pin 'atype phase outs))
                    (aep (d491-pin 'aep phase outs))
                    (arow (d491-pin 'arow phase outs))
                    (offer (d491-pin 'offer phase outs))
                    (aret (d491-pin 'aret phase outs))
                    (akind (d491-pin 'akind phase outs))
                    (aepoch (d491-pin 'aepoch phase outs))
                    (aerr (d491-pin 'aerr phase outs))
                    (aisdata (d491-pin 'aisdata phase outs))
                    (adata (4vec-part-select 0 (d491-width 0 5 5 256) (d491-pin 'adata phase outs)))
                    (afault (d491-pin 'afault phase outs))
                    (wb (d491-pin 'wb phase outs))
                    (wg (d491-pin 'wg phase outs))
                    (wf (d491-pin 'wf phase outs))
                    (rb (d491-pin 'rb phase outs))
                    (rg (d491-pin 'rg phase outs))
                    (rsone (d491-pin 'rsone phase outs))
                    (rstwo (d491-pin 'rstwo phase outs))
                    (wsone (d491-pin 'wsone phase outs))
                    (wstwo (d491-pin 'wstwo phase outs))
                    (mem (4vec-part-select (* 260 (- 3 (loghead 2 ptr))) (d491-width 0 6 8 260) (d491-pin 'mem phase outs)))
                    (mv (d491-pin 'mv phase outs))
                    (md (4vec-part-select 0 (d491-width 0 9 9 260) (d491-pin 'md phase outs)))
                    (gstate (d491-pin 'gstate phase outs))
                    (gowner (d491-pin 'gowner phase outs))
                    (gabort (d491-pin 'gabort phase outs))
                    (gtime (d491-pin 'gtime phase outs))
                    (gvalid (d491-pin 'gvalid phase outs))
                    (gprefix (d491-pin 'gprefix phase outs))
                    (gpop (d491-pin 'gpop phase outs))
                    (gfault (d491-pin 'gfault phase outs))
                    (mrun (d491-pin 'mrun phase outs))
                    (cstate (d491-pin 'cstate phase outs))
                    (cabort (d491-pin 'cabort phase outs))
                    (cpend (d491-pin 'cpend phase outs))
                    (cerror (d491-pin 'cerror phase outs))
                    (cprefix (d491-pin 'cprefix phase outs))
                    (tstate (d491-pin 'tstate phase outs))
                    (ttime (d491-pin 'ttime phase outs))
                    (tcap (d491-pin 'tcap phase outs))
                    (tfault (d491-pin 'tfault phase outs))
                    (reject (z641-port-pin 'reject phase outs))
                    (okind (z641-launch-pin 'okind phase outs))
                    (oepoch (z641-launch-pin 'oepoch phase outs))
                    (orow (z641-launch-pin 'orow phase outs))
                    (owrite (z641-launch-pin 'owrite phase outs))))
                  :in-theory (e/d (z641-at z641-count-state z641-port-state
                                   z641-launch-state d491-state-at)
                                  (4vec-part-select d491-width))
                  :do-not-induct t))
  :rule-classes nil)
