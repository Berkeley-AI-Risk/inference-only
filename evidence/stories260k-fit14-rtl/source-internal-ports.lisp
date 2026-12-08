(in-package "SV")
(include-book "source-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

; These internal observations share the service clock and state with the UART,
; tape and instruction trace. Measure the primitive pins and engine registers
; directly so that a proof can distinguish the saved digits from visible results.
(defconst *s260-internal-paths*
  (append
    (s260-child-paths '("core" "root")
      '("rst_n" "cancel_i" "request_value_i" "request_ready_o" "busy_q" "iteration_q" "radicand_shift_q"
        "remainder_q" "root_q" "response_valid_o" "response_result_o" "response_fault_o"))
    (s260-child-paths '("core" "divider")
      '("rst_n" "cancel_i" "request_numerator_i" "request_denominator_i" "request_ready_o" "busy_q"
        "iteration_q" "negative_q" "divide_by_zero_q" "divisor_q" "dividend_shift_q" "quotient_q"
        "remainder_q" "response_valid_o" "response_result_o" "response_fault_o"))
    (s260-child-paths '("core" "exponential")
      '("rst_n" "clear_i" "index_i" "response_valid_q" "response_index_fault_q" "low_data_q" "endpoint_select_q"
        "rom_data_q" "value_o" "response_valid_o" "response_fault_o" "range_fault_o"))
    (s260-child-paths '("core" "rotary_rom") '("AD" "DO" "OCE" "RESET"))
    (s260-child-paths '("core" "w10") '("activation_i" "weight_i" "product_o"))
    (s260-all-bank-ports '("ADA" "ADB" "DI" "DO" "ram_MEM" "bp_reg_sync"))
    (s260-child-paths '("tape_ram") '("bp_reg_sync"))
    '("packet" "well_formed" "byte_in")))

(defun s260-compile-internal-ports (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult src) state) (vl::vl-load *s260-source-loadconfig*))
       ((mv err board & bad) (vl::vl-design->sv-design "stories260k_board" src.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv :elaboration err state moddb aliases))
       (boundary (cdr (hons-assoc-equal "stories260k_boundary" (design->modalist board))))
       (service (cdr (assoc-equal "service" (module->insts boundary))))
       ((unless service) (mv :missing-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top service) :verbosep nil))
       ((when (or err constraints (not (hons-equal next (car (s260-machine))))))
        (mv :different-state-machine err state moddb aliases))
       (index (moddb-modname-get-index service moddb))
       ((mv err orig) (s260-service-contacts *s260-trace-paths* index moddb aliases))
       ((when err) (mv :original-contacts err state moddb aliases))
       ((mv err extra) (s260-service-contacts *s260-internal-paths* index moddb aliases))
       ((when err) (mv :internal-contacts err state moddb aliases))
       (original (with-fast-alist comb (svex-alist-compose orig comb)))
       ((unless (hons-equal original (cadr (s260-machine)))) (mv :different-original-ports nil state moddb aliases))
       (more (hons-copy (with-fast-alist comb (svex-alist-compose extra comb))))
       ((unless (and (no-duplicatesp-equal (s260-path-keys (append *s260-trace-paths* *s260-internal-paths*)))
                     (equal (svex-alist-keys more) (s260-path-keys *s260-internal-paths*))))
        (mv :port-keys nil state moddb aliases))
       ((mv root table & stack) (s14-pack-object more nil 0 nil))
       (- (fast-alist-free table)) (entries (reverse stack))
       ((unless (hons-equal more (s14-unpack-object entries nil 0 root))) (mv :round-trip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))
(defun s260-internal-port-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s260-compile-internal-ports state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's260-internal-port-event "Additional service port failed: ~x0 ~x1" err result)
        (value `(defconst *s260-internal-port-equations* (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))
(make-event (s260-internal-port-event state))
(defund s260-extra-port-table () *s260-internal-port-equations*)
(defund s260-instrumented-ports () (append (cadr (s260-machine)) (s260-extra-port-table)))
(defthmd s260-original-sample-prefix
  (implies (true-listp x) (equal (take (len x) (append x y)) x))
  :hints (("Goal" :induct (len x) :in-theory (enable take))))
(defthmd s260-port-sample-is-list
  (true-listp (svex-alist-eval table env))
  :hints (("Goal" :use ((:instance svex-env-p-of-svex-alist-eval (x table)))
           :in-theory (enable svex-env-p))))

(defun s260-instrumented-rise (prior pins fixed)
  (b* ((rst (car pins)) (rx (cadr pins)) (lo (s260-driving-env prior 0 rst rx fixed))
       (next (car (s260-machine))) (table (s260-instrumented-ports))
       (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed)))
    (mv (svex-alist-eval next hi) (svex-alist-eval table lo) (svex-alist-eval table hi))))
(defthm stories260k-rtl-internal-probes-extend-both-samples-of-the-same-service-edge
  (let ((original (s260-service-rise prior pins fixed)) (measured (s260-instrumented-rise prior pins fixed)))
    (and (equal (mv-nth 0 measured) (mv-nth 0 original))
         (equal (take (len (mv-nth 1 original)) (mv-nth 1 measured)) (mv-nth 1 original))
         (equal (take (len (mv-nth 2 original)) (mv-nth 2 measured)) (mv-nth 2 original))))
  :hints (("Goal" :in-theory (union-theories '(s260-service-rise s260-half-from-driving-env s260-instrumented-rise
                    s260-instrumented-ports svex-alist-eval-of-append s260-original-sample-prefix
                    s260-port-sample-is-list mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-instrumented-combinational-ports
  (implies (s260-projected-circuit-okp outputs inputs locals exprs (s260-instrumented-ports) '(("clk" . 0)))
    (let ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
      (equal (s260-port-values outputs pre) (svexlist-eval exprs (pairlis$ locals (s260-port-values inputs pre))))))
  :hints (("Goal" :use ((:instance s260-projected-circuit-denotes (table (s260-instrumented-ports))
                 (pins '(("clk" . 0))) (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
               (:instance s260-driving-low-clock (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-instrumented-register-ports
  (implies (and (s260-projected-successor-okp outputs inputs locals exprs (s260-instrumented-ports) (car (s260-machine)))
                (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((edge (s260-instrumented-rise prior pins fixed)))
      (equal (s260-port-values outputs (mv-nth 2 edge))
             (svexlist-eval exprs (pairlis$ locals (s260-port-values inputs (mv-nth 1 edge)))))))
  :hints (("Goal" :use ((:instance s260-projected-successor-denotes (table (s260-instrumented-ports)) (next (car (s260-machine)))
                  (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
