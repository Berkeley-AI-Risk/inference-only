(in-package "SV")
(include-book "board-pins" :dir :fit14-source-front
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/mods/compile" :dir :system)

(defconst *s03-source-loadconfig*
  (vl::make-vl-loadconfig
   :start-files '("hdl/board.sv" "hdl/boundary.sv" "hdl/service.sv" "hdl/sampler.sv"
                  "hdl/fixed_uart_rx.sv" "hdl/fixed_uart_tx.sv"
                  "hdl/gowin_pll.v" "hdl/gowin_pll_mod.v" "hdl/pll_init.v"
                  "hdl/core.sv" "hdl/cluster-mul.sv"
                  "hdl/board0_exact_rne_div_signed64_iterative.sv"
                  "hdl/board0_exact_isqrt_u45_iterative.sv"
                  "hdl/board1_fixed_attention_exp_lut_sync.sv" "hdl/board-primitives.sv")
   :include-dirs '("hdl") :search-path '("hdl")
   :defines (vl::vl-make-initial-defines '("SYNTHESIS"))))

(defun s03-source-child (instance parent modules)
  (cdr (assoc-equal (cdr (assoc-equal instance (module->insts parent))) modules)))

(defun s03-elaborate-source (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err (vl::vl-modulelist->names (vl::vl-design->mods bad)))
            nil state moddb aliases))
       (mods (design->modalist board))
       (top (cdr (assoc-equal (design->top board) mods)))
       (boundary (s03-source-child "chip" top mods))
       (service (s03-source-child "service" boundary mods))
       (sampler-name (cdr (assoc-equal "sampler" (module->insts service))))
       (sampler (s03-source-child "sampler" service mods))
       ((unless (and top boundary service sampler (equal sampler-name "stories260k_sampler")))
        (mv :missing-board-boundary-service-or-sampler nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top sampler-name) :verbosep nil))
       ((when (or err constraints))
        (mv (list :sampler-compilation err constraints) nil state moddb aliases))
       (selected (list top boundary service sampler
                       (s03-source-child "rx" service mods)
                       (s03-source-child "tx" service mods)))
       (data (hons-copy (list selected (list comb next))))
       ((mv root index count reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free index))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Fit03 source data has ~x0 distinct conses. The sampler has ~x1 assignments and ~x2 delays.~%"
              count (len comb) (len next))))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-source-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-elaborate-source state moddb aliases)
          (mv err result state moddb)))
      (if err
          (er soft 's03-source-event "Fit03 source extraction failed: ~x0" err)
        (value `(defconst *s03-source-data*
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-source-event state))

(defconst *s03-source-modules* (car *s03-source-data*))
(defconst *s03-source-sampler-tables* (cadr *s03-source-data*))

(defconst *s03-board* (nth 0 *s03-source-modules*))
(defconst *s03-boundary* (nth 1 *s03-source-modules*))
(defconst *s03-service* (nth 2 *s03-source-modules*))
(defconst *s03-sampler* (nth 3 *s03-source-modules*))

(defthm stories260k-fit03-source-board-and-uart-modules-agree-with-fit14
  (and (equal *s03-board* (s14-mod-by-name "stories260k_board"))
       (equal *s03-boundary* (s14-mod-by-name "stories260k_boundary"))
       (equal (nth 4 *s03-source-modules*) (s14-mod-by-name "fixed_uart_rx$CLKS_PER_BIT=234"))
       (equal (nth 5 *s03-source-modules*) (s14-mod-by-name "fixed_uart_tx$CLKS_PER_BIT=234")))
  :rule-classes nil)

(defthm stories260k-fit03-source-sampler-and-uart-use-the-service-wires
  (subsetp-equal
   (list (s14-instance-wire "core" "score_write" "score_write" 1)
         (s14-instance-wire "core" "score_index" "score_index" 9)
         (s14-instance-wire "core" "score" "score" 40)
         (s14-instance-wire "sampler" "clk" "clk" 1)
         (s14-instance-wire "sampler" "rst_n" "rst_n" 1)
         (s14-instance-wire "sampler" "clear" "clear" 1)
         (s14-instance-wire "sampler" "seed_write" "seed_write" 1)
         (s14-instance-wire "sampler" "seed_in" "pending_seed" 128)
         (s14-instance-wire "sampler" "score_write" "score_write" 1)
         (s14-instance-wire "sampler" "score_index" "score_index" 9)
         (s14-instance-wire "sampler" "score" "score" 40)
         (s14-instance-wire "sampler" "busy" "sample_busy" 1)
         (s14-instance-wire "sampler" "done" "done" 1)
         (s14-instance-wire "sampler" "token" "winner" 9)
         (s14-instance-wire "rx" "rst_n" "rst_n" 1)
         (s14-instance-wire "rx" "clk" "clk" 1)
         (s14-instance-wire "rx" "serial_i" "uart_rx" 1)
         (s14-instance-wire "tx" "rst_n" "rst_n" 1)
         (s14-instance-wire "tx" "clk" "clk" 1)
         (s14-instance-wire "tx" "serial_o" "uart_tx" 1))
   (module->aliaspairs *s03-service*))
  :rule-classes nil)

(defun s03-sampler-half (prior pins)
  (let ((env (append pins prior)))
    (with-fast-alist env
      (mv (svex-alist-eval (cadr *s03-source-sampler-tables*) env)
          (svex-alist-eval (car *s03-source-sampler-tables*) env)))))

(defun s03-sampler-rise (prior pins)
  (b* (((mv low pre) (s03-sampler-half prior (acons "clk" 0 pins)))
       ((mv high post) (s03-sampler-half low (acons "clk" 1 pins))))
    (mv high pre post)))
