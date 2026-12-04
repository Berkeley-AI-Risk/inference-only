(in-package "SV")
(include-book "centaur/sv/svex/svex-lattice" :dir :system)
(defthmd s14-monotone-snapshot-bounds-actual-equations
 (implies (svex-env-<<= lower concrete)
          (svex-env-<<= (svex-alist-mono-eval equations lower)
                        (svex-alist-eval equations concrete)))
 :hints (("Goal" :use ((:instance svex-alist-mono-eval-monotonic (x equations) (env1 lower) (env2 concrete))
                        (:instance svex-alist-eval-gte-mono-eval (x equations) (env concrete))
                        (:instance svex-env-<<=-transitive-1
                          (x (svex-alist-mono-eval equations lower))
                          (y (svex-alist-mono-eval equations concrete))
                          (z (svex-alist-eval equations concrete))))
          :in-theory (theory 'minimal-theory))))
(defthmd s14-identical-physical-pin-inputs-preserve-lower-bound
 (implies (svex-env-<<= lo hi)
   (svex-env-<<=
    (list* (cons "core_clk" level) (cons "service_rst_n" rst) (cons "uart_rx_d" rx) (append params lo))
    (list* (cons "core_clk" level) (cons "service_rst_n" rst) (cons "uart_rx_d" rx) (append params hi))))
 :hints (("Goal" :in-theory (enable svex-env-<<=-of-append svex-env-<<=-of-cons))))
