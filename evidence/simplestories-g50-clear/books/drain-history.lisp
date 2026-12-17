(in-package "SV")
(include-book "drain-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Start at the last byte of a CLEAR while the UART is waiting for
; the STEP result. The offer, acceptance and wired pulse are outputs.
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))
(defsvtv$ d491-uart :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst :hold 2))
   :overrides
   (("u_fixed_uart.state_q" mode :cond mode-test :output mode-seen)
    ("u_fixed_uart.clear_pending_q" pend :cond pend-test :output pend-seen)
    ("result_valid" result :cond result-test :output result-seen)
    ("u_fixed_uart.rx_valid" rvalid :cond rvalid-test :output rvalid-seen)
    ("u_fixed_uart.rx_byte" byte-in :cond byte-in-test :output byte-in-seen)
    ("u_fixed_uart.request_index_q" idx :cond idx-test :output idx-seen)
    ("u_fixed_uart.request_crc_q" crc :cond crc-test :output crc-seen)
    ("u_fixed_uart.request_token_low_q" lo :cond lo-test :output lo-seen)
    ("u_fixed_uart.request_token_high_q" hi :cond hi-test :output hi-seen)
    ("u_fixed_uart.request_opcode_q" op :cond op-test :output op-seen))
   :outputs (("u_fixed_uart.received_clear_frame" frame)))
  (:label rise :inputs (("core_clk_i" 1) ("app_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst-after))
   :outputs
   (("u_fixed_uart.state_q" new-mode)
    ("u_fixed_uart.clear_pending_q" new-pend)
    ("u_fixed_uart.clear_command_q" new-pulse)
    ("clear" public)
    ("cmd_valid" v)
    ("cmd_ready" r)
    ("cmd" cmd)
    ("command_token" token)
    ("decoded_clear" decoded)))))

(encapsulate nil
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(def-svtv-data-export d491-u-data)
(make-event
 '(def-svtv-refinement d491-uart d491-u-data
    :svtv-spec d491-u-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm d491-u-edge
    :svtv d491-uart :svtv-spec d491-u-spec
    :input-vars (rst rst-after) :spec-override-vars ()
    :override-vars (mode pend result rvalid byte-in idx crc lo hi op)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (frame new-mode new-pend new-pulse public v r cmd token decoded)
    :hyp (and (equal rst 1) (equal rst-after 1)
              (equal mode 2) (equal pend 0) (equal result 0)
              (equal rvalid 1) (equal byte-in crc) (equal idx 4)
              (equal op 2) (equal lo 0) (equal hi 0))
    :concl (and (equal frame 1) (equal new-mode 2) (equal new-pend 1)
                (equal new-pulse 1) (equal public 1)
                (equal v 1) (equal r 1) (equal cmd 2)
                (equal token 0) (equal decoded 1))))
(make-event
 '(def-svtv-to-fsm-thm d491-g50-clear-frame
    :svtv-spec-thmname d491-u-edge :eliminate-override-vars :all :rule-classes nil))
)

(make-event
 (b* ((svtv-data (svtv-data-set-design *g50-board-design* svtv-data))
      ((mv err svtv-data) (svtv-data-maybe-compute-flatten svtv-data))
      ((when err) (mv err nil state svtv-data))
      ((mv err names) (svtv-data-namemap->lhsmap
         '((uv . "u_fixed_uart.rx_valid")
           (ub . "u_fixed_uart.rx_byte")
           (ui . "u_fixed_uart.request_index_q")
           (uc . "u_fixed_uart.request_crc_q")
           (ul . "u_fixed_uart.request_token_low_q")
           (uh . "u_fixed_uart.request_token_high_q")
           (uo . "u_fixed_uart.request_opcode_q")) svtv-data)))
   (mv err (list 'defconst '*d491-u-probes* (list 'quote names)) state svtv-data)))

(defund d491-u-pin (key phase outs)
  (lhs-eval-zx (cdr (hons-get key *d491-u-probes*)) (nth phase outs)))


(defund d491-clear-byte (phase envs outs)
  (and (natp phase) (<= (+ phase 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval
         (d491-uart-fsm-constraints) (nthcdr phase envs) (nthcdr phase outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr phase envs)) '(nil nil nil))
       (equal (d491-pin 'rst phase envs) 1)
       (equal (d491-pin 'rst (+ 2 phase) envs) 1)
       (equal (d491-pin 'u-state phase outs) 2)
       (equal (d491-pin 'u-pending phase outs) 0)
       (equal (d491-pin 'u-result phase outs) 0)
       (equal (d491-u-pin 'uv phase outs) 1)
       (unsigned-byte-p 8 (d491-u-pin 'uc phase outs))
       (equal (d491-u-pin 'ub phase outs) (d491-u-pin 'uc phase outs))
       (equal (d491-u-pin 'ui phase outs) 4)
       (equal (d491-u-pin 'uo phase outs) 2)
       (equal (d491-u-pin 'ul phase outs) 0)
       (equal (d491-u-pin 'uh phase outs) 0)))

(defund d491-public (phase outs)
  (and (equal (d491-pin 'u-state phase outs) 2)
       (equal (d491-pin 'u-pending phase outs) 1)
       (equal (d491-pin 'clr phase outs) 1)
       (equal (d491-pin 'u-clear phase outs) 1)
       (equal (d491-pin 'u-valid phase outs) 1)
       (equal (d491-pin 'u-rdy phase outs) 1)
       (equal (d491-pin 'u-cmd phase outs) 2)
       (equal (d491-pin 'u-token phase outs) 0)
       (equal (d491-pin 'u-decode phase outs) 1)))

(defthm d491-busy-clear-accepted
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (d491-clear-byte phase envs outs)
             (and (equal (d491-pin 'u-frame phase outs) 1)
                  (d491-public (+ 2 phase) outs)
                  (equal (d491-pin 'clr (+ 2 phase) outs) 1))))
  :hints (("Goal"
           :use ((:instance d491-g50-clear-frame (base-cycle phase) (base-cycle+2 (+ 2 phase))))
           :in-theory (e/d (d491-u-pin d491-pin d491-clear-byte d491-public)
                           (d491-uart-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

; Even with VALID high and a handshake, an expired attention timer
; faults at this edge. This companion tests the excluded endpoint.
(defsvtv$ d491-late :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst :hold 2))
   :overrides
   (("u_machine.u_machine.machine_release_q" mrun :cond mrun-test :output mrun-seen)
    ("u_machine.model_lock_core_sync_q" lock :cond lock-test :output lock-seen)
    ("u_machine.u_machine.root_terminal" terminal :cond terminal-test :output terminal-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.clear_i" clr :cond clr-test :output clr-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.state_q" mode :cond mode-test :output mode-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.compute_cycles_q" age :cond age-test :output age-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.private_cache_response_valid_i" v :cond v-test :output v-seen))
   :outputs (("u_machine.u_machine.u_six_layers.u_datapath.u_attention.cache_response_known_handshake" take)))
  (:label rise :inputs (("core_clk_i" 1) ("app_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst-after))
   :outputs (("u_machine.u_machine.u_six_layers.u_datapath.u_attention.range_fault_o" fault)))))

(encapsulate nil
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(def-svtv-data-export d491-l-data)
(make-event
 '(def-svtv-refinement d491-late d491-l-data
    :svtv-spec d491-l-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm d491-l-edge
    :svtv d491-late :svtv-spec d491-l-spec
    :input-vars (rst rst-after) :spec-override-vars ()
    :override-vars (mode age v mrun clr lock terminal)
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :output-vars (take fault)
    :hyp (and (equal rst 1) (equal rst-after 1) (equal mrun 3) (equal lock 1) (equal terminal 0)
              (equal clr 0) (equal mode 27) (equal v 1) (<= 40000000 age))
    :concl (and (equal take 1) (equal fault 1))))
(make-event
 '(def-svtv-to-fsm-thm d491-g50-expired-handshake
    :svtv-spec-thmname d491-l-edge :eliminate-override-vars :all :rule-classes nil))
)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; All times below count rising edges from the accepted raw request.
; D denotes sampling, not the endpoint's preceding scheduling edge.
(defund d491-budget (c d g0 b0 a0)
  (and (posp c) (natp d) (< c d) (natp g0) (natp b0) (natp a0)
       (< (+ g0 d 8) 49999999) (< b0 49999999)
       (<= (+ a0 c) 40000000)
       (<= (+ d 9) (+ c 40000000))))

(defund d491-index (n base) (+ base (* 2 n)))
(defund d491-phase (n c d)
  (cond ((equal n 0) 0)
        ((<= n c) 1)
        ((<= n d) 2)
        (t (+ 2 (- n d)))))
(defund d491-gt (n d g0) (if (<= n (+ d 8)) (+ n g0) 0))
(defund d491-bt (n d b0) (if (equal n 0) b0 (if (<= n d) (1- n) 0)))
(defund d491-age (n c a0) (if (<= n c) (+ n a0) (- n (+ 1 c))))
(defund d491-pulse (n k) (if (equal n k) 1 0))

(defthm d491-deadlines
  (let ((p (d491-phase n c d)) (clr (d491-pulse n c)) (rv (d491-pulse n d))
        (gt (d491-gt n d g0)) (bt (d491-bt n d b0)) (age (d491-age n c a0)))
    (implies (and (d491-budget c d g0 b0 a0) (natp n) (<= n (+ d 9)))
             (and (d491-limits p clr rv gt bt age)
                  (equal (d491-next p clr rv) (d491-phase (1+ n) c d))
                  (equal (d491-g-next p gt) (d491-gt (1+ n) d g0))
                  (equal (d491-b-next p rv bt) (d491-bt (1+ n) d b0))
                  (equal (d491-t-next clr age) (d491-age (1+ n) c a0)))))
  :hints (("Goal" :in-theory (enable d491-budget d491-limits d491-phase d491-next
                                      d491-gt d491-bt d491-age d491-pulse unsigned-byte-p)))
  :rule-classes nil)

(defthm d491-attention-cutoff
  (implies (and (posp c) (natp d) (< c d))
           (iff (< (d491-age (+ d 9) c a0) 40000000)
                (<= d (+ 39999991 c))))
  :hints (("Goal" :in-theory (enable d491-age)))
  :rule-classes nil)

(assert-event (and (d491-budget 10746 40010737 6 0 589)
                   (not (d491-budget 10746 40010738 6 0 589))
                   (equal (d491-age (+ 40010737 9) 10746 589) 39999999)
                   (equal (d491-age (+ 40010738 9) 10746 589) 40000000)))

(in-theory (disable fsm-eval g50-candidate-board-fsm d491-next d491-g-next d491-b-next d491-t-next))

(defund d491-station (n base c d g0 b0 a0 epoch ptr row word outs)
  (let ((phase (d491-index n base)) (p (d491-phase n c d)))
    (d491-inv p epoch ptr row word (d491-gt n d g0) (d491-bt n d b0)
              (d491-age n c a0) (d491-state-at p ptr phase outs))))

(defund d491-transfer (n base c d outs)
  (let ((phase (d491-index n base)) (p (d491-phase n c d)))
    (d491-events p (d491-pulse n c) (d491-pulse n d) (d491-events-at p phase outs))))

; The final CLEAR byte and the single sampled raw reply are
; required at C and D respectively. At C we do not assume the offer,
; acceptance or internal pulse. At other edges no further pulse occurs.
(defund d491-environment (n base c d word envs outs)
  (let* ((phase (d491-index n base)) (p (d491-phase n c d))
         (clr (d491-pin 'clr phase outs)) (rv (d491-pin 'rv phase envs)))
    (and (d491-clock phase envs outs) (d491-digital phase envs outs)
         (if (equal n c)
             (d491-clear-byte (- phase 2) envs outs)
           (equal clr 0))
         (equal rv (d491-pulse n d))
         (d491-service p clr rv word (d491-external-at phase envs outs)))))

(defthm d491-observed-command
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp base) (natp n) (d491-environment n base c d word envs outs))
             (and (equal (d491-pin 'clr (d491-index n base) outs) (d491-pulse n c))
                  (implies (equal n c) (d491-public (d491-index c base) outs)))))
  :hints (("Goal"
           :use ((:instance d491-busy-clear-accepted (phase (- (d491-index n base) 2))))
           :in-theory (enable d491-environment d491-index d491-pulse)))
  :rule-classes nil)

(local (defthm d491-index-next
  (equal (d491-index (1+ n) base) (+ 2 (d491-index n base)))
  :hints (("Goal" :in-theory (enable d491-index)))))

(defthm d491-station-step
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp base) (natp n) (<= n (+ d 9))
                  (d491-budget c d g0 b0 a0)
                  (d491-config epoch ptr row word)
                  (d491-station n base c d g0 b0 a0 epoch ptr row word outs)
                  (d491-environment n base c d word envs outs))
             (and (d491-station (1+ n) base c d g0 b0 a0 epoch ptr row word outs)
                  (d491-transfer n base c d outs))))
  :hints (("Goal"
           :use (d491-deadlines d491-observed-command
                 (:instance d491-clock-step
                  (phase (d491-index n base)) (p (d491-phase n c d))
                  (gt (d491-gt n d g0)) (bt (d491-bt n d b0)) (age (d491-age n c a0))))
           :in-theory (enable d491-station d491-environment d491-transfer d491-advance)
           :do-not '(preprocess) :do-not-induct t))
  :rule-classes nil)

; The only recursion in the hypothesis checks clock and environment
; conditions. No invariant or intermediate ownership appears in it.
(defun d491-window (n base c d word envs outs)
  (if (zp n) t
    (and (d491-environment (1- n) base c d word envs outs)
         (d491-window (1- n) base c d word envs outs))))

(defthm d491-run-from-issue
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (natp base) (<= n (+ d 10))
                  (d491-budget c d g0 b0 a0) (d491-config epoch ptr row word)
                  (d491-station 0 base c d g0 b0 a0 epoch ptr row word outs)
                  (d491-window n base c d word envs outs))
             (and (d491-station n base c d g0 b0 a0 epoch ptr row word outs)
                  (implies (and (natp k) (< k n))
                           (and (d491-station k base c d g0 b0 a0 epoch ptr row word outs)
                                (d491-transfer k base c d outs)
                                (d491-environment k base c d word envs outs))))))
  :hints (("Goal" :induct (d491-window n base c d word envs
                                        (fsm-eval envs initst (g50-candidate-board-fsm)))
                  :do-not '(generalize fertilize))
          ("Subgoal *1/2" :use ((:instance d491-station-step (n (1- n))))
                          :cases ((equal k (1- n)))))
  :rule-classes nil)

(in-theory (disable d491-window))
