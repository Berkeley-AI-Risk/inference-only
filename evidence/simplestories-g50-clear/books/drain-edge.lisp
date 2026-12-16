(in-package "SV")
(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; One low/rising/low interval on the shared 25 MHz clock. Temporary
; cuts name actual observations once def-svtv-to-fsm-thm eliminates them.
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ d491-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("app_clk_i" 0)
            ("reset_n_i" rst :hold 2)
            ("private_model_locked_i" locked :hold 2)
            ("private_endpoint_upstream_fault_i" up :hold 2)
            ("private_endpoint_rsp_valid_i" rv :hold 2)
            ("private_endpoint_rsp_error_i" err :hold 2)
            ("private_endpoint_rsp_data_i" data :hold 2)
            ("private_endpoint_req_ready_i" rdy :hold 2))
   :overrides
   (("u_machine.app_runtime_release_q" arun :cond arun-test :output arun-seen)
    ("u_machine.kv_write_pending_q" wp :cond wp-test :output wp-seen)
    ("u_machine.u_shared.kv_owner_q" sowner :cond sowner-test :output sowner-seen)
    ("u_machine.u_shared.kv_return_valid_q" sreturn :cond sreturn-test :output sreturn-seen)
    ("u_machine.u_shared.kv_return_error_q" serr :cond serr-test :output serr-seen)
    ("u_machine.u_shared.kv_return_data_q" sdata :cond sdata-test :output sdata-seen)
    ("u_machine.u_shared.stop_q" stop :cond stop-test :output stop-seen)
    ("u_machine.u_shared.u_backend.cmd_valid_q" bcmd :cond bcmd-test :output bcmd-seen)
    ("u_machine.u_shared.u_backend.cmd_kv_q" bkv :cond bkv-test :output bkv-seen)
    ("u_machine.u_shared.u_backend.cmd_write_q" bwr :cond bwr-test :output bwr-seen)
    ("u_machine.u_shared.u_backend.kv_busy_q" bbusy :cond bbusy-test :output bbusy-seen)
    ("u_machine.u_shared.u_backend.kv_response_q" bret :cond bret-test :output bret-seen)
    ("u_machine.u_shared.u_backend.kv_data_q" bdata :cond bdata-test :output bdata-seen)
    ("u_machine.u_shared.u_backend.read_head_q" bhead :cond bhead-test :output bhead-seen)
    ("u_machine.u_shared.u_backend.read_tail_q" btail :cond btail-test :output btail-seen)
    ("u_machine.u_shared.u_backend.read_count_q" bcount :cond bcount-test :output bcount-seen)
    ("u_machine.u_shared.u_backend.read_nonempty_q" bnon :cond bnon-test :output bnon-seen)
    ("u_machine.u_shared.u_backend.read_space_q" bspace :cond bspace-test :output bspace-seen)
    ("u_machine.u_shared.u_backend.read_owner_q" owners :cond owners-test :output owners-seen)
    ("u_machine.u_shared.u_backend.watchdog_q" btime :cond btime-test :output btime-seen)
    ("u_machine.u_shared.u_backend.fault_o" bfault :cond bfault-test :output bfault-seen)
    ("u_machine.u_boundary.core_release_q" crun :cond crun-test :output crun-seen)
    ("u_machine.u_boundary.app_release_q" drun :cond drun-test :output drun-seen)
    ("u_machine.u_boundary.core_fault_q" dfault :cond dfault-test :output dfault-seen)
    ("u_machine.u_boundary.kv_read_rsp_stalled_q" stallr :cond stallr-test :output stallr-seen)
    ("u_machine.u_boundary.kv_write_cpl_stalled_q" stallw :cond stallw-test :output stallw-seen)
    ("u_machine.u_boundary.model_rsp_stalled_q" stallm :cond stallm-test :output stallm-seen)
    ("u_machine.u_boundary.core_clear_pending_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_boundary.core_clear_drained_o" drain :cond drain-test :output drain-seen)
    ("u_machine.u_boundary.core_clear_seen_q" seen :cond seen-test :output seen-seen)
    ("u_machine.u_boundary.core_epoch_q" dep :cond dep-test :output dep-seen)
    ("u_machine.u_boundary.core_outstanding_q" outstanding :cond outstanding-test :output outstanding-seen)
    ("u_machine.u_boundary.app_boundary_i.state_q" astate :cond astate-test :output astate-seen)
    ("u_machine.u_boundary.app_boundary_i.read_kind_q" atype :cond atype-test :output atype-seen)
    ("u_machine.u_boundary.app_boundary_i.read_epoch_q" aep :cond aep-test :output aep-seen)
    ("u_machine.u_boundary.app_boundary_i.read_row_word_q" arow :cond arow-test :output arow-seen)
    ("u_machine.u_boundary.app_boundary_i.offer_q" offer :cond offer-test :output offer-seen)
    ("u_machine.u_boundary.app_boundary_i.return_valid_q" aret :cond aret-test :output aret-seen)
    ("u_machine.u_boundary.app_boundary_i.return_kind_q" akind :cond akind-test :output akind-seen)
    ("u_machine.u_boundary.app_boundary_i.return_epoch_q" aepoch :cond aepoch-test :output aepoch-seen)
    ("u_machine.u_boundary.app_boundary_i.return_fault_q" aerr :cond aerr-test :output aerr-seen)
    ("u_machine.u_boundary.app_boundary_i.return_is_data_q" aisdata :cond aisdata-test :output aisdata-seen)
    ("u_machine.u_boundary.app_boundary_i.return_data_q" adata :cond adata-test :output adata-seen)
    ("u_machine.u_boundary.app_boundary_i.fault_q" afault :cond afault-test :output afault-seen)
    ("u_machine.u_boundary.response_fifo_i.write_binary_q" wb :cond wb-test :output wb-seen)
    ("u_machine.u_boundary.response_fifo_i.write_gray_q" wg :cond wg-test :output wg-seen)
    ("u_machine.u_boundary.response_fifo_i.write_full_q" wf :cond wf-test :output wf-seen)
    ("u_machine.u_boundary.response_fifo_i.read_binary_q" rb :cond rb-test :output rb-seen)
    ("u_machine.u_boundary.response_fifo_i.read_gray_q" rg :cond rg-test :output rg-seen)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync1_q" rsone :cond rsone-test :output rsone-seen)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync2_q" rstwo :cond rstwo-test :output rstwo-seen)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync1_q" wsone :cond wsone-test :output wsone-seen)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync2_q" wstwo :cond wstwo-test :output wstwo-seen)
    ("u_machine.u_boundary.response_fifo_i.memory_q" mem :cond mem-test :output mem-seen)
    ("u_machine.u_boundary.response_fifo_i.m_valid_q" mv :cond mv-test :output mv-seen)
    ("u_machine.u_boundary.response_fifo_i.m_data_q" md :cond md-test :output md-seen)
    ("u_machine.u_kv_integrity.state_q" gstate :cond gstate-test :output gstate-seen)
    ("u_machine.u_kv_integrity.owner_q" gowner :cond gowner-test :output gowner-seen)
    ("u_machine.u_kv_integrity.aborted_q" gabort :cond gabort-test :output gabort-seen)
    ("u_machine.u_kv_integrity.watchdog_q" gtime :cond gtime-test :output gtime-seen)
    ("u_machine.u_kv_integrity.cache_valid_q" gvalid :cond gvalid-test :output gvalid-seen)
    ("u_machine.u_kv_integrity.prefix_q" gprefix :cond gprefix-test :output gprefix-seen)
    ("u_machine.u_kv_integrity.population_q" gpop :cond gpop-test :output gpop-seen)
    ("u_machine.u_kv_integrity.fault_q" gfault :cond gfault-test :output gfault-seen)
    ("u_machine.u_machine.machine_release_q" mrun :cond mrun-test :output mrun-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.state_q" cstate :cond cstate-test :output cstate-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.read_aborted_q" cabort :cond cabort-test :output cabort-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.pending_persisted_q" cpend :cond cpend-test :output cpend-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.response_fault_q" cerror :cond cerror-test :output cerror-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.committed_prefix_q" cprefix :cond cprefix-test :output cprefix-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.state_q" tstate :cond tstate-test :output tstate-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.compute_cycles_q" ttime :cond ttime-test :output ttime-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.captured_cache_kind_q" tcap :cond tcap-test :output tcap-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.range_fault_o" tfault :cond tfault-test :output tfault-seen)
    ("u_fixed_uart.clear_command_q" clr :cond clr-test :output clr-seen)
    ("u_machine.model_cdc_app_fault" mcdc :cond mcdc-test :output mcdc-seen)
    ("u_machine.core_fault_to_boundary_q" cofault :cond cofault-test :output cofault-seen)
    ("u_machine.auth_fault" auth :cond auth-test :output auth-seen)
    ("u_machine.model_cdc_core_fault" cdc :cond cdc-test :output cdc-seen)
    ("u_machine.model_lock_core_sync_q" lockcore :cond lockcore-test :output lockcore-seen)
    ("u_machine.u_shared.model_queue_valid" modelq :cond modelq-test :output modelq-seen)
    ("u_machine.u_shared.kv_queue_valid" kvq :cond kvq-test :output kvq-seen)
    ("u_machine.u_shared.model_req_valid_i" modelf :cond modelf-test :output modelf-seen)
    ("u_machine.u_boundary.model_lock_core_sync_q" modelock :cond modelock-test :output modelock-seen)
    ("u_machine.u_boundary.req_fifo_m_valid" requestv :cond requestv-test :output requestv-seen)
    ("u_machine.u_boundary.request_fifo_destination_fault" dstfault :cond dstfault-test :output dstfault-seen)
    ("u_machine.u_boundary.core_fault_app_sync_q" syncfault :cond syncfault-test :output syncfault-seen)
    ("u_machine.u_boundary.response_fifo_source_fault" srcfault :cond srcfault-test :output srcfault-seen)
    ("u_machine.u_boundary.request_fifo_source_fault" dsrc :cond dsrc-test :output dsrc-seen)
    ("u_machine.u_boundary.response_fifo_destination_fault" ddst :cond ddst-test :output ddst-seen)
    ("u_machine.u_boundary.app_fault_core_sync_q" asyn :cond asyn-test :output asyn-seen)
    ("u_machine.u_boundary.response_fifo_i.source_fault_q" fsrc :cond fsrc-test :output fsrc-seen)
    ("u_machine.u_boundary.response_fifo_i.source_payload_fault" fpay :cond fpay-test :output fpay-seen)
    ("u_machine.u_kv_integrity.hash_fault" hashfault :cond hashfault-test :output hashfault-seen)
    ("u_machine.u_kv_integrity.epoch_q" ge :cond ge-test :output ge-seen)
    ("u_machine.u_machine.arbiter_fail" arb :cond arb-test :output arb-seen)
    ("u_machine.u_machine.shell_terminal_latched" shell :cond shell-test :output shell-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.protocol_fault_now" tissue :cond tissue-test :output tissue-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.upstream_fault_i" cup :cond cup-test :output cup-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.upstream_fault_i" tup :cond tup-test :output tup-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.exp_range_fault" texp :cond texp-test :output texp-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.capture_kind_fault" tk :cond tk-test :output tk-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.summary_fault" tsum :cond tsum-test :output tsum-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.accumulator_memory_fault" tmem :cond tmem-test :output tmem-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.accumulator_tag_fault" ttag :cond ttag-test :output ttag-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.accumulator_initialization_fault" tini :cond tini-test :output tini-seen))
   :outputs
   (("u_machine.u_shared.u_backend.raw_fire" fire)
    ("u_machine.u_shared.u_backend.read_issue" issue)
    ("u_machine.u_shared.u_backend.returning_kv" backtake)
    ("u_machine.u_shared.u_backend.timed_out" btimeout)
    ("u_machine.u_shared.kv_retire" stx)
    ("u_machine.u_shared.backend_kv_ready" bready)
    ("u_machine.u_boundary.app_boundary_i.endpoint_response_handshake" txapp)
    ("u_machine.u_boundary.response_fifo_i.source_push" push)
    ("u_machine.u_boundary.response_fifo_i.destination_pop" pop)
    ("u_machine.u_boundary.response_take" take)
    ("u_machine.u_boundary.request_take" adm)
    ("u_machine.u_machine.root_terminal" rootbad)
    ("u_machine.u_kv_integrity.m_rd_rsp_valid" valid)
    ("u_machine.u_kv_integrity.m_rd_rsp_ready" ready)
    ("u_machine.u_kv_integrity.m_rd_rsp_fault" poisoned)
    ("u_machine.u_kv_integrity.m_rd_rsp_data" payload)
    ("u_machine.u_kv_integrity.s_rd_rsp_valid" cancel)
    ("u_machine.u_kv_integrity.s_rd_rsp_ready" cancelready)
    ("u_machine.u_kv_integrity.s_rd_rsp_fault" cancelerr)
    ("u_machine.u_kv_integrity.s_rd_rsp_data" canceldata)
    ("u_machine.u_kv_integrity.timeout_now" gtimeout)
    ("u_machine.u_kv_integrity.tag_write" tagwrite)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.kv_read_rsp_valid_i" gcache)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.kv_read_rsp_ready_o" gcacheready)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.kv_read_rsp_data_i" gcachedata)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.committed_payload_take" commit)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.pending_payload_take" precommit)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_valid_o" cresp)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_fault_o" cerr)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_ready_i" cready)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_key_vector_o" ckey)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_value_vector_o" cvalue)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_key_exponent_o" cke)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_value_exponent_o" cve)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.attention_rsp_from_pending_o" cfrom)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.private_cache_response_valid_i" tvalid)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.private_cache_response_ready_o" tready)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.clear_i" tclear)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.private_cache_response_fault_i" terr)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.cache_response_known_handshake" thand)
    ("private_endpoint_req_valid_o" rawvalid)
    ("private_endpoint_req_write_o" rawwrite)))
  (:label rise :inputs (("core_clk_i" 1) ("app_clk_i" 1)))
  (:label after :inputs (("core_clk_i" 0) ("app_clk_i" 0) ("reset_n_i" rst-after))
   :outputs
   (("u_machine.app_runtime_release_q" new-arun)
    ("u_machine.kv_write_pending_q" new-wp)
    ("u_machine.u_shared.kv_owner_q" new-sowner)
    ("u_machine.u_shared.kv_return_valid_q" new-sreturn)
    ("u_machine.u_shared.kv_return_error_q" new-serr)
    ("u_machine.u_shared.kv_return_data_q" new-sdata)
    ("u_machine.u_shared.stop_q" new-stop)
    ("u_machine.u_shared.u_backend.cmd_valid_q" new-bcmd)
    ("u_machine.u_shared.u_backend.cmd_kv_q" new-bkv)
    ("u_machine.u_shared.u_backend.cmd_write_q" new-bwr)
    ("u_machine.u_shared.u_backend.kv_busy_q" new-bbusy)
    ("u_machine.u_shared.u_backend.kv_response_q" new-bret)
    ("u_machine.u_shared.u_backend.kv_data_q" new-bdata)
    ("u_machine.u_shared.u_backend.read_head_q" new-bhead)
    ("u_machine.u_shared.u_backend.read_tail_q" new-btail)
    ("u_machine.u_shared.u_backend.read_count_q" new-bcount)
    ("u_machine.u_shared.u_backend.read_nonempty_q" new-bnon)
    ("u_machine.u_shared.u_backend.read_space_q" new-bspace)
    ("u_machine.u_shared.u_backend.read_owner_q" new-owners)
    ("u_machine.u_shared.u_backend.watchdog_q" new-btime)
    ("u_machine.u_shared.u_backend.fault_o" new-bfault)
    ("u_machine.u_boundary.core_release_q" new-crun)
    ("u_machine.u_boundary.app_release_q" new-drun)
    ("u_machine.u_boundary.core_fault_q" new-dfault)
    ("u_machine.u_boundary.kv_read_rsp_stalled_q" new-stallr)
    ("u_machine.u_boundary.kv_write_cpl_stalled_q" new-stallw)
    ("u_machine.u_boundary.model_rsp_stalled_q" new-stallm)
    ("u_machine.u_boundary.core_clear_pending_q" new-pending)
    ("u_machine.u_boundary.core_clear_drained_o" new-drain)
    ("u_machine.u_boundary.core_clear_seen_q" new-seen)
    ("u_machine.u_boundary.core_epoch_q" new-dep)
    ("u_machine.u_boundary.core_outstanding_q" new-outstanding)
    ("u_machine.u_boundary.app_boundary_i.state_q" new-astate)
    ("u_machine.u_boundary.app_boundary_i.read_kind_q" new-atype)
    ("u_machine.u_boundary.app_boundary_i.read_epoch_q" new-aep)
    ("u_machine.u_boundary.app_boundary_i.read_row_word_q" new-arow)
    ("u_machine.u_boundary.app_boundary_i.offer_q" new-offer)
    ("u_machine.u_boundary.app_boundary_i.return_valid_q" new-aret)
    ("u_machine.u_boundary.app_boundary_i.return_kind_q" new-akind)
    ("u_machine.u_boundary.app_boundary_i.return_epoch_q" new-aepoch)
    ("u_machine.u_boundary.app_boundary_i.return_fault_q" new-aerr)
    ("u_machine.u_boundary.app_boundary_i.return_is_data_q" new-aisdata)
    ("u_machine.u_boundary.app_boundary_i.return_data_q" new-adata)
    ("u_machine.u_boundary.app_boundary_i.fault_q" new-afault)
    ("u_machine.u_boundary.response_fifo_i.write_binary_q" new-wb)
    ("u_machine.u_boundary.response_fifo_i.write_gray_q" new-wg)
    ("u_machine.u_boundary.response_fifo_i.write_full_q" new-wf)
    ("u_machine.u_boundary.response_fifo_i.read_binary_q" new-rb)
    ("u_machine.u_boundary.response_fifo_i.read_gray_q" new-rg)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync1_q" new-rsone)
    ("u_machine.u_boundary.response_fifo_i.read_gray_sync2_q" new-rstwo)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync1_q" new-wsone)
    ("u_machine.u_boundary.response_fifo_i.write_gray_sync2_q" new-wstwo)
    ("u_machine.u_boundary.response_fifo_i.memory_q" new-mem)
    ("u_machine.u_boundary.response_fifo_i.m_valid_q" new-mv)
    ("u_machine.u_boundary.response_fifo_i.m_data_q" new-md)
    ("u_machine.u_kv_integrity.state_q" new-gstate)
    ("u_machine.u_kv_integrity.owner_q" new-gowner)
    ("u_machine.u_kv_integrity.aborted_q" new-gabort)
    ("u_machine.u_kv_integrity.watchdog_q" new-gtime)
    ("u_machine.u_kv_integrity.cache_valid_q" new-gvalid)
    ("u_machine.u_kv_integrity.prefix_q" new-gprefix)
    ("u_machine.u_kv_integrity.population_q" new-gpop)
    ("u_machine.u_kv_integrity.fault_q" new-gfault)
    ("u_machine.u_machine.machine_release_q" new-mrun)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.state_q" new-cstate)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.read_aborted_q" new-cabort)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.pending_persisted_q" new-cpend)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.response_fault_q" new-cerror)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.committed_prefix_q" new-cprefix)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.state_q" new-tstate)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.compute_cycles_q" new-ttime)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.captured_cache_kind_q" new-tcap)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_attention.range_fault_o" new-tfault)))))


; P is a proof index. 0 issues, 1 waits for CLEAR, 2 waits for the raw
; sample, 3..11 follow the return, 12 is the settled post-discard state.
(defun d491-b (x) (if x 1 0))
(defun d491-gray (x) (logxor x (ash x -1)))
(defun d491-next (p clr rv)
  (cond ((equal p 1) (if (equal clr 1) 2 1))
        ((equal p 2) (if (equal rv 1) 3 2))
        (t (1+ p))))

(defund d491-tagged (epoch word)
  (+ (ash 2 258) (ash epoch 257) word))

(defund d491-width (p lo hi w)
  (if (and (<= lo p) (<= p hi)) w 0))

(defund d491-config (epoch ptr row word)
  (and (unsigned-byte-p 1 epoch) (unsigned-byte-p 3 ptr)
       (unsigned-byte-p 4 row) (<= row 8) (unsigned-byte-p 256 word)
       (implies (equal row 8) (unsigned-byte-p 16 word))))

(defund d491-inv (p epoch ptr row word gt bt age q)
  (b* (((list arun wp sowner sreturn serr sdata stop bcmd bkv
               bwr bbusy bret bdata bhead btail bcount bnon bspace
               owners btime bfault crun drun dfault stallr stallw stallm
               pending drain seen dep outstanding astate atype aep arow
               offer aret akind aepoch aerr aisdata adata afault wb
               wg wf rb rg rsone rstwo wsone wstwo mem
               mv md gstate gowner gabort gtime gvalid gprefix gpop
               gfault mrun cstate cabort cpend cerror cprefix tstate ttime
               tcap tfault) q)
       (inc (loghead 3 (1+ ptr)))
       (old (d491-gray ptr)) (new (d491-gray inc))
       (owned (and (<= 1 p) (<= p 2)))
       (active (< p 10))
       (canceled (<= 2 p)))
    (and
     (equal arun 7) (equal crun 7) (equal drun 7) (equal mrun 3)
     (equal wp 0) (equal stop 0) (equal bfault 0) (equal afault 0)
     (equal dfault 0) (equal stallr 0) (equal stallw 0) (equal stallm 0)
     (equal gfault 0) (equal tfault 0)
     ; One already authorized command. At issue its tag has not yet
     ; entered the backend owner ring. No other slot needs initialization.
     (equal bcmd (d491-b (equal p 0)))
     (implies (equal p 0) (and (equal bkv 1) (equal bwr 0) (equal bhead btail)))
     (equal bcount (d491-b owned)) (equal bnon (d491-b owned)) (equal bspace 1)
     (implies owned (equal owners 1))
     (equal bbusy (d491-b (<= p 3))) (equal bret (d491-b (equal p 3)))
     (implies (equal p 3) (equal bdata word))
     (equal sowner (d491-b (<= p 4))) (equal sreturn (d491-b (equal p 4)))
     (implies (equal p 4) (and (equal sdata word) (equal serr 0)))
     (equal astate (d491-b (<= p 4))) (equal offer 0)
     (implies (<= p 4) (and (equal atype 2) (equal aep epoch) (equal arow row)))
     (equal aret (d491-b (equal p 5)))
     (implies (equal p 5)
              (and (equal akind 2) (equal aepoch epoch) (equal aerr 0)
                   (equal aisdata 1) (equal adata word)))
     ; The FIFO moves one packed response, not just a valid bit.
     (equal wb (if (<= p 5) ptr inc)) (equal wg (if (<= p 5) old new))
     (equal wf 0)
     (equal rb (if active ptr inc)) (equal rg (if active old new))
     (equal rsone (if (<= p 10) old new)) (equal rstwo (if (<= p 11) old new))
     (equal wsone (if (<= p 6) old new)) (equal wstwo (if (<= p 7) old new))
     (implies (and (<= 6 p) (<= p 8)) (equal mem (d491-tagged epoch word)))
     (equal mv (d491-b (equal p 9)))
     (implies (equal p 9) (equal md (d491-tagged epoch word)))
     (equal outstanding (d491-b active))
     (equal dep (if canceled (- 1 epoch) epoch))
     (implies (not canceled) (equal seen 0))
     (equal pending (d491-b (and active canceled)))
     (equal drain (d491-b (equal p 10)))
     ; Preserve just the waiting owner until the typed handshake.
     (equal gstate (cond (active 6) ((equal p 10) 18) (t 0)))
     (equal gowner (if (<= p 10) 2 0))
     (equal gabort (d491-b (and canceled (<= p 10))))
     (equal gvalid 0)
     (implies canceled (and (equal gpop 0) (equal gprefix 0)
                            (equal cpend 0) (equal cprefix 0) (equal tcap 0)))
     (equal cstate (cond ((<= p 10) 6) ((equal p 11) 7) (t 0)))
     (implies (<= p 10) (equal cabort (d491-b canceled)))
     (implies (equal p 11) (equal cerror 1))
     (if canceled (equal tstate (if (equal p 12) 0 27))
       (or (equal tstate 3) (equal tstate 5) (equal tstate 14)))
     (equal gtime gt) (equal btime bt) (equal ttime age))))

(defund d491-service (p clr rv word ext)
  (b* (((list rst locked up rv-pin err data rdy rst-after clear-pin
               mcdc cofault auth cdc lockcore modelq kvq modelf modelock
               requestv dstfault syncfault srcfault dsrc ddst asyn fsrc fpay
               hashfault ge arb shell tissue cup tup texp tk
               tsum tmem ttag tini) ext))
    (and (equal rst 1) (equal rst-after 1) (equal locked 1) (equal up 0) (equal err 0)
         (equal clear-pin clr) (equal rv-pin rv)
         (implies (equal p 0) (equal rdy 1))
         (implies (equal rv 1) (equal data word))
         ; No unrelated request in this isolated service window.
         (equal kvq 0) (equal modelq 0) (equal modelf 0) (equal requestv 0)
         (equal mcdc 0) (equal cdc 0) (equal cofault 0) (equal auth 0)
         (equal modelock 1) (equal lockcore 1)
         (equal dstfault 0) (equal syncfault 0) (equal srcfault 0)
         (equal dsrc 0) (equal ddst 0) (equal asyn 0)
         (equal fsrc 0) (equal fpay 0) (equal hashfault 0) (< ge (1- (ash 1 64)))
         (equal arb 0) (equal shell 0) (equal tissue 0) (equal cup 0)
         (equal tup 0) (equal texp 0) (equal tk 0) (equal tsum 0) (equal tmem 0)
         (equal ttag 0) (equal tini 0))))

(defund d491-events (p clr rv obs)
  (b* (((list fire issue backtake btimeout stx bready txapp push pop
               take adm rootbad valid ready poisoned payload cancel cancelready
               cancelerr canceldata gtimeout tagwrite gcache gcacheready gcachedata commit precommit
               cresp cerr cready ckey cvalue cke cve cfrom tvalid
               tready tclear terr thand rawvalid rawwrite) obs)
       (issue-now (d491-b (equal p 0)))
       (retire (d491-b (equal p 9)))
       (discard (d491-b (equal p 10)))
       (consume (d491-b (equal p 11))))
    (and (equal fire issue-now) (equal issue issue-now)
         (equal rawvalid issue-now) (implies (equal p 0) (equal rawwrite 0))
         (equal backtake rv) (equal btimeout 0) (equal gtimeout 0) (equal rootbad 0)
         (implies (equal p 3) (equal bready 1))
         (equal stx (d491-b (equal p 4))) (equal txapp stx)
         (equal push (d491-b (equal p 5))) (equal pop retire)
         (equal adm 0) (equal take retire) (equal valid retire)
         (implies (equal p 9) (and (equal ready 1) (equal poisoned 1) (equal payload 0)))
         (equal cancel discard) (equal gcache discard)
         (implies (equal p 10)
                  (and (equal cancelready 1) (equal cancelerr 0) (equal canceldata 0)
                       (equal gcacheready 1) (equal gcachedata 0)))
         (equal tagwrite 0) (equal commit 0) (equal precommit 0)
         (equal tclear clr) (equal cresp consume) (equal tvalid consume) (equal thand consume)
         (implies (equal p 11)
                  (and (equal cerr 1) (equal cready 1) (equal cfrom 0)
                       (equal ckey 0) (equal cvalue 0) (equal cke 0) (equal cve 0)
                       (equal terr 1) (equal tready 1))))))

(defund d491-limits (p clr rv gt bt age)
  (and (unsigned-byte-p 4 p) (< p 12)
       (unsigned-byte-p 1 clr) (unsigned-byte-p 1 rv)
       (implies (equal clr 1) (equal p 1))
       (implies (equal rv 1) (equal p 2))
       (unsigned-byte-p 26 gt) (unsigned-byte-p 26 bt) (unsigned-byte-p 32 age)
       (< gt 49999999) (< bt 49999999) (implies (equal clr 0) (< age 40000000))))

(defun d491-g-next (p gt) (if (< p 10) (1+ gt) 0))
(defun d491-b-next (p rv bt) (if (and (or (equal p 1) (equal p 2)) (equal rv 0)) (1+ bt) 0))
(defun d491-t-next (clr age) (if (equal clr 1) 0 (1+ age)))

(defund d491-advance (p clr rv epoch ptr row word gt bt age obs newq)
  (and (d491-events p clr rv obs)
       (d491-inv (d491-next p clr rv) epoch ptr row word
                 (d491-g-next p gt) (d491-b-next p rv bt) (d491-t-next clr age) newq)))


(encapsulate nil
(local (defthm d491-integer-4vec
  (implies (integerp x) (equal (4vec x x) x))
  :hints (("Goal" :in-theory (enable 4vec)))))
(local (fgl::add-fgl-rewrite d491-integer-4vec))
(local (defthm d491-upper-4vec
  (implies (and (integerp x) (integerp y))
           (equal (4vec->upper (4vec x y)) x))
  :hints (("Goal" :in-theory (enable 4vec 4vec->upper)))))
(local (fgl::add-fgl-rewrite d491-upper-4vec))
(local (defthm d491-lower-4vec
  (implies (and (integerp x) (integerp y))
           (equal (4vec->lower (4vec x y)) y))
  :hints (("Goal" :in-theory (enable 4vec 4vec->lower)))))
(local (fgl::add-fgl-rewrite d491-lower-4vec))
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(def-svtv-data-export d491-data)
(make-event
 '(def-svtv-refinement d491-edge d491-data
    :svtv-spec d491-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm d491-law
    :svtv d491-edge :svtv-spec d491-spec
    :input-vars (rst locked up rv err data rdy rst-after)
    :spec-override-vars ()
    :override-vars (arun wp sowner sreturn serr stop bcmd bkv
                   bwr bbusy bret bhead btail bcount bnon bspace
                   btime bfault crun drun dfault stallr stallw stallm
                   pending drain seen dep outstanding astate atype aep
                   arow offer aret akind aepoch aerr aisdata afault
                   wb wg wf rb rg rsone rstwo wsone
                   wstwo mv gstate gowner gabort gtime gvalid gprefix
                   gpop gfault mrun cstate cabort cpend cerror cprefix
                   tstate ttime tcap tfault clr mcdc cofault auth
                   cdc lockcore modelq kvq modelf modelock requestv dstfault
                   syncfault srcfault dsrc ddst asyn fsrc fpay hashfault
                   ge arb shell tissue cup tup texp tk
                   tsum tmem ttag tini)
    :override-var-bindings ((sdata (4vec sdata-hi sdata-lo))
                            (bdata (4vec bdata-hi bdata-lo))
                            (owners (4vec owners-hi owners-lo))
                            (adata (4vec adata-hi adata-lo))
                            (mem (4vec mem-hi mem-lo))
                            (md (4vec md-hi md-lo)))
    :unsigned-byte-hyps t :rule-classes nil :lemma-args (:rule-classes nil)
    :lemma-svtv-run-args (:boolvars nil)
    :output-vars (fire issue backtake btimeout stx bready txapp push
                   pop take adm rootbad valid ready poisoned payload
                   cancel cancelready cancelerr canceldata gtimeout tagwrite gcache gcacheready
                   gcachedata commit precommit cresp cerr cready ckey cvalue
                   cke cve cfrom tvalid tready tclear terr thand
                   rawvalid rawwrite
                  new-arun new-wp new-sowner new-sreturn new-serr new-sdata new-stop new-bcmd
                   new-bkv new-bwr new-bbusy new-bret new-bdata new-bhead new-btail new-bcount
                   new-bnon new-bspace new-owners new-btime new-bfault new-crun new-drun new-dfault
                   new-stallr new-stallw new-stallm new-pending new-drain new-seen new-dep new-outstanding
                   new-astate new-atype new-aep new-arow new-offer new-aret new-akind new-aepoch
                   new-aerr new-aisdata new-adata new-afault new-wb new-wg new-wf new-rb
                   new-rg new-rsone new-rstwo new-wsone new-wstwo new-mem new-mv new-md
                   new-gstate new-gowner new-gabort new-gtime new-gvalid new-gprefix new-gpop new-gfault
                   new-mrun new-cstate new-cabort new-cpend new-cerror new-cprefix new-tstate new-ttime
                   new-tcap new-tfault)
    :output-parts (fire issue backtake btimeout stx bready txapp push
                   pop take adm rootbad valid ready poisoned (4vec-part-select 0 (d491-width p 9 9 256) payload)
                   cancel cancelready cancelerr canceldata gtimeout tagwrite gcache gcacheready
                   gcachedata commit precommit cresp cerr cready ckey cvalue
                   cke cve cfrom tvalid tready tclear terr thand
                   rawvalid rawwrite
                   new-arun new-wp new-sowner new-sreturn new-serr (4vec-part-select 0 (d491-width (d491-next p clr rv) 4 4 256) new-sdata) new-stop new-bcmd
                   new-bkv new-bwr new-bbusy new-bret (4vec-part-select 0 (d491-width (d491-next p clr rv) 3 3 256) new-bdata) new-bhead new-btail new-bcount
                   new-bnon new-bspace (4vec-part-select (4vec->lower new-bhead) (d491-width (d491-next p clr rv) 1 2 1) new-owners) new-btime new-bfault new-crun new-drun new-dfault
                   new-stallr new-stallw new-stallm new-pending new-drain new-seen new-dep new-outstanding
                   new-astate new-atype new-aep new-arow new-offer new-aret new-akind new-aepoch
                   new-aerr new-aisdata (4vec-part-select 0 (d491-width (d491-next p clr rv) 5 5 256) new-adata) new-afault new-wb new-wg new-wf new-rb
                   new-rg new-rsone new-rstwo new-wsone new-wstwo (4vec-part-select (* 260 (- 3 (loghead 2 ptr))) (d491-width (d491-next p clr rv) 6 8 260) new-mem) new-mv (4vec-part-select 0 (d491-width (d491-next p clr rv) 9 9 260) new-md)
                   new-gstate new-gowner new-gabort new-gtime new-gvalid new-gprefix new-gpop new-gfault
                   new-mrun new-cstate new-cabort new-cpend new-cerror new-cprefix new-tstate new-ttime
                   new-tcap new-tfault)
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and
               (d491-config epoch ptr row word)
               (d491-limits p clr rv gt bt age)
               (unsigned-byte-p 256 sdata-hi) (unsigned-byte-p 256 sdata-lo)
               (unsigned-byte-p 256 bdata-hi) (unsigned-byte-p 256 bdata-lo)
               (unsigned-byte-p 32 owners-hi) (unsigned-byte-p 32 owners-lo)
               (unsigned-byte-p 256 adata-hi) (unsigned-byte-p 256 adata-lo)
               (unsigned-byte-p 1040 mem-hi) (unsigned-byte-p 1040 mem-lo)
               (unsigned-byte-p 260 md-hi) (unsigned-byte-p 260 md-lo)
               (d491-service p clr rv word (list rst locked up rv err data rdy rst-after
                   clr mcdc cofault auth cdc lockcore modelq kvq
                   modelf modelock requestv dstfault syncfault srcfault dsrc ddst
                   asyn fsrc fpay hashfault ge arb shell tissue
                   cup tup texp tk tsum tmem ttag tini))
               (d491-inv p epoch ptr row word gt bt age
                         (list arun wp sowner sreturn serr (4vec-part-select 0 (d491-width p 4 4 256) (4vec sdata-hi sdata-lo)) stop bcmd
                   bkv bwr bbusy bret (4vec-part-select 0 (d491-width p 3 3 256) (4vec bdata-hi bdata-lo)) bhead btail bcount
                   bnon bspace (4vec-part-select (4vec->lower bhead) (d491-width p 1 2 1) (4vec owners-hi owners-lo)) btime bfault crun drun dfault
                   stallr stallw stallm pending drain seen dep outstanding
                   astate atype aep arow offer aret akind aepoch
                   aerr aisdata (4vec-part-select 0 (d491-width p 5 5 256) (4vec adata-hi adata-lo)) afault wb wg wf rb
                   rg rsone rstwo wsone wstwo (4vec-part-select (* 260 (- 3 (loghead 2 ptr))) (d491-width p 6 8 260) (4vec mem-hi mem-lo)) mv (4vec-part-select 0 (d491-width p 9 9 260) (4vec md-hi md-lo))
                   gstate gowner gabort gtime gvalid gprefix gpop gfault
                   mrun cstate cabort cpend cerror cprefix tstate ttime
                   tcap tfault)))
    :concl (d491-advance p clr rv epoch ptr row word gt bt age
                (list fire issue backtake btimeout stx bready txapp push
                   pop take adm rootbad valid ready poisoned (4vec-part-select 0 (d491-width p 9 9 256) payload)
                   cancel cancelready cancelerr canceldata gtimeout tagwrite gcache gcacheready
                   gcachedata commit precommit cresp cerr cready ckey cvalue
                   cke cve cfrom tvalid tready tclear terr thand
                   rawvalid rawwrite)
                (list new-arun new-wp new-sowner new-sreturn new-serr (4vec-part-select 0 (d491-width (d491-next p clr rv) 4 4 256) new-sdata) new-stop new-bcmd
                   new-bkv new-bwr new-bbusy new-bret (4vec-part-select 0 (d491-width (d491-next p clr rv) 3 3 256) new-bdata) new-bhead new-btail new-bcount
                   new-bnon new-bspace (4vec-part-select (4vec->lower new-bhead) (d491-width (d491-next p clr rv) 1 2 1) new-owners) new-btime new-bfault new-crun new-drun new-dfault
                   new-stallr new-stallw new-stallm new-pending new-drain new-seen new-dep new-outstanding
                   new-astate new-atype new-aep new-arow new-offer new-aret new-akind new-aepoch
                   new-aerr new-aisdata (4vec-part-select 0 (d491-width (d491-next p clr rv) 5 5 256) new-adata) new-afault new-wb new-wg new-wf new-rb
                   new-rg new-rsone new-rstwo new-wsone new-wstwo (4vec-part-select (* 260 (- 3 (loghead 2 ptr))) (d491-width (d491-next p clr rv) 6 8 260) new-mem) new-mv (4vec-part-select 0 (d491-width (d491-next p clr rv) 9 9 260) new-md)
                   new-gstate new-gowner new-gabort new-gtime new-gvalid new-gprefix new-gpop new-gfault
                   new-mrun new-cstate new-cabort new-cpend new-cerror new-cprefix new-tstate new-ttime
                   new-tcap new-tfault))))
(make-event
 '(def-svtv-to-fsm-thm d491-physical-clock
    :svtv-spec-thmname d491-law :eliminate-override-vars :all :rule-classes nil))
)
