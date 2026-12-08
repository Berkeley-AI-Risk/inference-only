(in-package "SV")
(include-book "source-declarations" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-gates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/mods/compile" :dir :system)
(include-book "centaur/sv/svex/env-ops" :dir :system)
(local (acl2::set-slow-alist-action nil))

; Each path is resolved by the very same flattening that supplies next state.
; Use primitive CE pins in addition to the source logical enables.
(defun s260-core-port-paths (signals)
  (if (endp signals) nil
    (cons (cons "core" (svar->name (car signals)))
          (s260-core-port-paths (cdr signals)))))

(defun s260-child-paths (parent fields)
  (if (endp fields) nil
    (cons (append parent (car fields))
          (s260-child-paths parent (cdr fields)))))

(defun s260-bank-plane-ports (n bank half fields)
  (if (zp n) nil
    (append (s260-bank-plane-ports (1- n) bank half fields)
            (s260-child-paths (list "core" bank half "plane" (1- n) "cell_ram") fields))))

(defun s260-all-bank-ports (fields)
  (append (s260-bank-plane-ports 16 "kc_mem_bank" 0 fields)
          (s260-bank-plane-ports 16 "kc_mem_bank" 1 fields)
          (s260-bank-plane-ports 16 "vc_mem_bank" 0 fields)
          (s260-bank-plane-ports 16 "vc_mem_bank" 1 fields)))

(defun s260-scalar-fetch-ports (n bank)
  (if (zp n) nil
    (cons (list* "core" bank (1- n) "fetch_reg" "CE")
          (s260-scalar-fetch-ports (1- n) bank))))

(defun s260-all-scalar-fetch-ports (banks)
  (if (endp banks) nil
    (append (s260-scalar-fetch-ports (cdar banks) (caar banks))
            (s260-all-scalar-fetch-ports (cdr banks)))))

(defconst *s260-scalar-fetch-banks*
  '(("token_operand_bit" . 10) ("ss_operand_bit" . 48) ("den_operand_bit" . 48)
    ("a_operand_bit" . 64) ("b_operand_bit" . 64) ("c_operand_bit" . 64)
    ("e_operand_bit" . 32) ("best_operand_bit" . 48) ("winner_operand_bit" . 10)))

(defconst *s260-work-enable-paths*
  (append '(("tape_ram" . "CEA") ("tape_ram" . "CEB") ("core" "rotary_rom" . "CE"))
          (s260-core-port-paths (append *s260-source-access-controls* *s260-source-leaf-controls*))
          (s260-all-bank-ports '("CEA" "CEB"))
          (s260-all-scalar-fetch-ports *s260-scalar-fetch-banks*)))

(defconst *s260-serial-paths*
  (append '("clk" "uart_rx" "tx_ready" "tx_byte")
          (s260-child-paths '("rx") (strip-cars *s14-rx-fields*))
          (s260-child-paths '("tx") '("counter_q" "bit_q" "shift_q" "busy_q"
                                      "byte_valid_i" "byte_ready_o" "byte_i"))))

(defconst *s260-core-execution-paths*
  (s260-child-paths '("core")
    '("rst_n" "cancel" "start" "first_pos" "last_pos" "last_q" "busy" "live" "slow" "final_age"
      "bad_issue" "bad_result" "block_first" "block_last" "use_w10"
      "div_ready" "div_valid" "div_fault" "root_ready" "root_valid" "root_fault"
      "exp_valid" "exp_fault" "exp_range" "exp_value" "exp_index" "root_value" "quotient"
      "multiply" "mul_a" "mul_b" "activation" "coefficient" "w10_product"
      "accumulator" "product" "simple_value" "mac_value" "weight_addr" "weight_q"
      "rotary_sine" "rotary_data" "sin_q" "cos_q" "tape_addr" "tape_data"
      "token_q" "token_operand" "ss_q" "ss_operand" "den_q" "den_operand"
      "a_q" "a_operand" "b_q" "b_operand" "c_q" "c_operand" "e_q" "e_operand"
      "best_q" "best_operand" "winner_q" "winner_operand"
      "x_ra" "x_wa" "x_q" "n_ra" "n_wa" "n_q" "q_ra" "q_wa" "q_q"
      "k_ra" "k_wa" "k_q" "v_ra" "v_wa" "v_q" "out_ra" "out_wa" "out_q"
      "kc_ra" "kc_wa" "kc_q" "kc_selected" "vc_ra" "vc_wa" "vc_q" "vc_selected"
      "score_ra" "score_wa" "score_q" "prob_ra" "prob_wa" "prob_q"
      "max_ra" "max_wa" "max_q" "sum_ra" "sum_wa" "sum_q" "att_ra" "att_wa" "att_q"
      "gate_ra" "gate_wa" "gate_q" "up_ra" "up_wa" "up_q" "logit_ra" "logit_wa" "logit_q")))

(defconst *s260-trace-paths*
  (append '("uart_tx" "rst_n" "clear" "busy" "done" "length" "cached" "winner" "sending"
            ("tape_ram" . "ADA") ("tape_ram" . "ADB") ("tape_ram" . "DI") ("tape_ram" . "DO")
            ("core" . "pc") ("core" . "age") ("core" . "pos") ("core" . "ell")
            ("core" . "ii") ("core" . "jj") ("core" . "kk") ("core" . "fault")
            ("core" . "arg0") ("core" . "arg1") ("core" . "arg2") ("core" . "arg3")
            ("core" . "result")
            "rx_index" "opcode" "low_byte" "high_byte" "checksum" "rx_valid" "rx_byte"
            "argument" "append_ok" "start" "respond" "response_token" "kind" "tx_index"
            "response_kind" "response_low" "response_high" "response_crc" "tape_read"
            "tape_word" "tape_write_data" ("tape_ram" . "ram_MEM")
            ("core" . "op") ("core" . "ni") ("core" . "nj") ("core" . "nk"))
          *s260-serial-paths* *s260-core-execution-paths* *s260-work-enable-paths*))

(defun s260-path-keys (paths)
  (if (endp paths) nil
    (cons (make-svar :name (car paths)) (s260-path-keys (cdr paths)))))

(defconst *s260-fixed-input-paths*
  (append '(("core" . "weight_rom") ("core" "exponential" . "endpoint_value")
            ("core" "exponential" . "value_mem") ("core" "rotary_rom" . "awidth")
            ("core" "rotary_rom" . "ram_MEM") ("tape_ram" . "bit_width_a0")
            ("tape_ram" . "bit_width_a1") ("tape_ram" . "bit_width_d0")
            ("tape_ram" . "bit_width_d1"))
          (s260-all-bank-ports '("bit_width_a0" "bit_width_a1" "bit_width_d0"))))

(defun s260-service-contacts (paths index moddb aliases)
  (declare (xargs :mode :program :stobjs (moddb aliases)))
  (if (endp paths) (mv nil nil)
    (b* ((path (car paths))
         ((mv err wire wireidx bitsel) (moddb-path->wireidx/decl path index moddb))
         ((when (or err bitsel)) (mv (list path err bitsel) nil))
         (width (wire->width wire))
         ((when (or (zp width) (and (member-equal path *s260-work-enable-paths*) (not (equal width 1)))))
          (mv (list path :invalid-width width) nil))
         (rhs (lhs->svex-zero (lhs-concat width (get-alias wireidx aliases) nil)))
         ((mv err rest) (s260-service-contacts (cdr paths) index moddb aliases)))
      (mv err (acons (make-svar :name path) rhs rest)))))

(defun s260-compile-service (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult src) state) (vl::vl-load *s260-source-loadconfig*))
       ((mv err board & bad) (vl::vl-design->sv-design "stories260k_board" src.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv :elaboration-error err state moddb aliases))
       (service-name (cdr (assoc-equal "service" (module->insts (s14-mod-by-name "stories260k_boundary")))))
       (mods (design->modalist board))
       ((unless (and (s14-same-corep mods)
                     (equal (s14-collect-modules *s14-control-modules* mods) *s14-front-modules*)))
        (mv :different-service nil state moddb aliases))
       (design (change-design board :top service-name))
       ((mv err comb next constraints & & & moddb aliases) (svex-design-compile design :verbosep nil))
       ((when (or err constraints)) (mv :compile err state moddb aliases))
       (index (moddb-modname-get-index service-name moddb))
       ((mv err probes) (s260-service-contacts *s260-trace-paths* index moddb aliases))
       ((when err) (mv :missing-port err state moddb aliases))
       (observed (with-fast-alist comb (svex-alist-compose probes comb)))
       (free (set::difference (set::union (svex-alist-vars comb) (svex-alist-vars next))
                              (set::mergesort (svex-alist-keys next))))
       (expected (s260-path-keys (append '("clk" "rst_n" "uart_rx") *s260-fixed-input-paths*)))
       ((unless (and (set-equiv free expected) (no-duplicatesp-equal expected)
                     (no-duplicatesp-equal (svex-alist-keys next))
                     (no-duplicatesp-equal (svex-alist-keys observed))
                     (equal (svex-alist-keys observed) (s260-path-keys *s260-trace-paths*))))
        (mv :unexpected-inputs-or-contacts free state moddb aliases))
       (- (cw "Whole source service: ~x0 assignments, ~x1 delay equations, ~x2 contacts, ~x3 external inputs.~%"
              (len comb) (len next) (len probes) (len free)))
       (table (hons-copy (list next observed free)))
       ((mv root index-table & reversed) (s14-pack-object table nil 0 nil))
       (- (fast-alist-free index-table))
       (entries (reverse reversed))
       ((unless (hons-equal table (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun s260-service-tables-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s260-compile-service state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's260-compile-service "Source machine check failed: ~x0 ~x1" err result)
        (value `(defconst *s260-service-tables* (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s260-service-tables-event state))
(defund s260-machine () *s260-service-tables*)

(defthm stories260k-rtl-service-has-only-pin-and-configuration-inputs
  (and (equal (len (car (s260-machine))) 1812)
       (equal (svex-alist-keys (cadr (s260-machine))) (s260-path-keys *s260-trace-paths*))
       (set-equiv (caddr (s260-machine))
                  (s260-path-keys (append '("clk" "rst_n" "uart_rx") *s260-fixed-input-paths*))))
  :hints (("Goal" :in-theory (enable s260-machine))) :rule-classes nil)

(defun s260-service-half-clock (prior level rst rx fixed)
  (let ((env (list* (cons "clk" level) (cons "rst_n" rst) (cons "uart_rx" rx)
                    (append (svex-env-extract (s260-path-keys *s260-fixed-input-paths*) fixed) prior))))
    (with-fast-alist env
      (mv (svex-alist-eval (car (s260-machine)) env)
          (svex-alist-eval (cadr (s260-machine)) env)))))

(defun s260-service-rise (prior pins fixed)
  (b* (((mv low pre) (s260-service-half-clock prior 0 (car pins) (cadr pins) fixed))
       ((mv high post) (s260-service-half-clock low 1 (car pins) (cadr pins) fixed)))
    (mv high pre post)))

(defun s260-source-trace (pins prior fixed)
  (if (endp pins) nil
    (b* (((mv next pre post) (s260-service-rise prior (car pins) fixed)))
      (cons (list pre post) (s260-source-trace (cdr pins) next fixed)))))

(defthm stories260k-rtl-service-samples-each-rising-edge
  (equal (len (s260-source-trace pins prior fixed)) (len pins))
  :hints (("Goal" :induct (s260-source-trace pins prior fixed)
           :in-theory (union-theories '(s260-source-trace len endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
