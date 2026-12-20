(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; Reuse the compiled-contact check from G42 on the guarded G50 wrapper.
; The protocol includes the full typed write, completion, and read return.
(defconst *fq468-kv-guard-port-pairs*
  '(("clk" "clk" 1)
    ("reset_n" "reset_n" 1)
    ("clear_i" "clear_i" 1)
    ("model_locked_i" "model_locked_i" 1)
    ("kv_write_req_valid_o" "s_wr_valid" 1)
    ("kv_write_req_ready_i" "s_wr_ready" 1)
    ("kv_write_req_layer_o" "s_wr_layer" 3)
    ("kv_write_req_position_o" "s_wr_position" 12)
    ("kv_write_req_head_o" "s_wr_head" 2)
    ("kv_write_req_row_word_o" "s_wr_word" 4)
    ("kv_write_req_shadow_address_o" "s_wr_shadow" 19)
    ("kv_write_req_data_o" "s_wr_data" 256)
    ("kv_write_cpl_valid_i" "s_wr_cpl_valid" 1)
    ("kv_write_cpl_ready_o" "s_wr_cpl_ready" 1)
    ("kv_write_cpl_fault_i" "s_wr_cpl_fault" 1)
    ("kv_read_req_valid_o" "s_rd_valid" 1)
    ("kv_read_req_ready_i" "s_rd_ready" 1)
    ("kv_read_req_layer_o" "s_rd_layer" 3)
    ("kv_read_req_position_o" "s_rd_position" 12)
    ("kv_read_req_head_o" "s_rd_head" 2)
    ("kv_read_req_row_word_o" "s_rd_word" 4)
    ("kv_read_req_shadow_address_o" "s_rd_shadow" 19)
    ("kv_read_rsp_valid_i" "s_rd_rsp_valid" 1)
    ("kv_read_rsp_ready_o" "s_rd_rsp_ready" 1)
    ("kv_read_rsp_fault_i" "s_rd_rsp_fault" 1)
    ("kv_read_rsp_data_i" "s_rd_rsp_data" 256)))

(defun fq468-kv-guard-hierarchical-names (rows side prefix)
  (if (endp rows)
      nil
    (let ((port (nth side (car rows))))
      (cons (cons (make-svar :name port) (str::cat prefix port))
            (fq468-kv-guard-hierarchical-names (cdr rows) side prefix)))))

(defun fq468-kv-compiled-ports-in-order (namemap names)
  (if (endp names)
      nil
    (cons (cdr (assoc-equal (caar names) namemap))
          (fq468-kv-compiled-ports-in-order namemap (cdr names)))))

(define fq468-kv-compile-guard-contacts ((design design-p))
  :verify-guards nil
  (with-local-stobj svtv-data
    (mv-let (core guard svtv-data)
      (b* ((svtv-data (update-svtv-data->design design svtv-data))
           ((mv err svtv-data) (svtv-data-compute-flatten svtv-data))
           ((when err) (prog2$ (raise "~@0" err) (mv nil nil svtv-data)))
           (core-names (fq468-kv-guard-hierarchical-names *fq468-kv-guard-port-pairs* 0 "u_machine.u_machine."))
           (guard-names (fq468-kv-guard-hierarchical-names *fq468-kv-guard-port-pairs* 1 "u_machine.u_kv_integrity."))
           ((mv core-err core-map) (svtv-data-namemap->lhsmap core-names svtv-data))
           ((mv guard-err guard-map) (svtv-data-namemap->lhsmap guard-names svtv-data))
           ((when (or core-err guard-err))
            (prog2$ (raise "Missing guarded K/V port: ~x0 ~x1" core-err guard-err)
                    (mv nil nil svtv-data))))
        (mv (fq468-kv-compiled-ports-in-order core-map core-names)
            (fq468-kv-compiled-ports-in-order guard-map guard-names)
            svtv-data))
      (mv core guard))))

(make-event
 (mv-let (core guard) (fq468-kv-compile-guard-contacts *g50-board-design*)
   `(progn (defconst *fq468-kv-compiled-core-ports* ',core)
           (defconst *fq468-kv-compiled-guard-ports* ',guard))))

(defun fq468-kv-guard-port-widths-match (lhses rows)
  (if (endp rows)
      (endp lhses)
    (and (consp lhses) (equal (lhs-width (car lhses)) (caddar rows))
         (fq468-kv-guard-port-widths-match (cdr lhses) (cdr rows)))))

(defthm fq468-g50-core-and-integrity-guard-share-the-typed-kv-port-slices
  (and (fq468-kv-guard-port-widths-match *fq468-kv-compiled-core-ports* *fq468-kv-guard-port-pairs*)
       (equal *fq468-kv-compiled-core-ports* *fq468-kv-compiled-guard-ports*))
  :rule-classes nil)

(defun fq468-kv-read-compiled-ports (lhses sample)
  (if (endp lhses)
      nil
    (cons (lhs-eval-zx (car lhses) sample)
          (fq468-kv-read-compiled-ports (cdr lhses) sample))))

(defthm fq468-g50-core-and-integrity-guard-observe-identical-kv-transfers
  (equal (fq468-kv-read-compiled-ports *fq468-kv-compiled-core-ports* (nth k physical-trace))
         (fq468-kv-read-compiled-ports *fq468-kv-compiled-guard-ports* (nth k physical-trace)))
  :hints (("Goal" :use fq468-g50-core-and-integrity-guard-share-the-typed-kv-port-slices
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
