(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-port" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-weight-read-physical-paths* '(("core" . "weight_read") ("core" . "weight_addr") ("core" . "weight_q")))
(defconst *s03-weight-rom-port* (make-svar :name '("core" . "weight_rom")))
(defconst *s03-weight-clock-formals* '("en" "a" "m" "old"))

(defun s03-weight-clock-values (inputs image)
  (list (car inputs) (cadr inputs) image (caddr inputs)))

(defconst *s03-weight-clock-bindings*
  (pairlis$ *s03-weight-clock-formals*
            (s03-weight-clock-values (s03-work-low-equations *s03-weight-read-physical-paths*)
                                     (svex-var *s03-weight-rom-port*))))
(defconst *s03-resolved-weight-clock-expression*
  (with-fast-alist *s03-weight-clock-bindings*
    (svexlist-rewrite-top (svexlist-subst (list (s260-weight-row-form)) *s03-weight-clock-bindings*))))

(local (defthmd s03-the-physical-fit03-weight-clock-matches-the-trusted-rtl-array-form
  (s03-core-probe-miters-pass-p (s03-work-high-equations '(("core" . "weight_q"))) *s03-resolved-weight-clock-expression*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-work-high-equations) (:e s03-core-probe-miters-pass-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-weight-expression-is-the-substituted-array-form
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst (list term) binds)) env)
         (list (svex-eval term (svex-alist-eval binds env))))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst
                                        svexlist-eval-of-cons svexlist-eval-nil)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compilation-weight-image-variable-denotes-the-source-input
  (equal (svex-eval (svex-var *s03-weight-rom-port*) env)
         (svex-env-lookup *s03-weight-rom-port* env))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-var->name)))))

(defthmd s03-fit03-physical-weight-pre-read-selects-the-source-image
  (let* ((edge (s03-work-edge env))
         (inputs (s03-measured-paths *s03-weight-read-physical-paths* (mv-nth 1 edge))))
    (equal (s03-measured-paths '(("core" . "weight_q")) (mv-nth 2 edge))
           (list
            (svex-eval (s260-weight-row-form)
                       (pairlis$ *s03-weight-clock-formals*
                                 (s03-weight-clock-values inputs (svex-env-lookup *s03-weight-rom-port* env)))))))
  :hints (("Goal"
           :use (s03-the-physical-fit03-weight-clock-matches-the-trusted-rtl-array-form
                 s03-the-compilation-weight-image-variable-denotes-the-source-input
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-high-equations '(("core" . "weight_q"))))
                            (ys *s03-resolved-weight-clock-expression*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths '(("core" . "weight_q"))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-weight-read-physical-paths*))
                 (:instance s03-the-checked-weight-expression-is-the-substituted-array-form
                            (term (s260-weight-row-form)) (binds *s03-weight-clock-bindings*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-weight-clock-formals*)
                            (vals (s03-weight-clock-values (s03-work-low-equations *s03-weight-read-physical-paths*)
                                                         (svex-var *s03-weight-rom-port*)))))
           :in-theory (union-theories '((:e s03-work-high-equations) (:e s03-work-low-equations)
                                        (:e s03-known-measured-paths-p) (:e svexlist-rewrite-top)
                                        (:e svexlist-subst) (:e s260-weight-row-form) (:e svex-var)
                                        (:e len) (:e svarlist-p) (:e pairlis$) s03-weight-clock-values
                                        svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-extract-binds-its-first-model-key
  (implies (consp keys)
    (svex-env-boundp (car keys) (svex-env-extract keys env)))
  :hints (("Goal" :expand ((svex-env-extract keys env))
           :in-theory (enable svex-env-boundp)))))

(local (defthmd s03-prefix-for-nonweight-inputs-does-not-mask-the-weight-image
  (equal (svex-env-lookup *s03-weight-rom-port*
            (list* (cons "rst_n" rst) (cons "uart_rx" rx) (cons *s03-sampler-rom-key* image) tail))
         (svex-env-lookup *s03-weight-rom-port* tail))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local (defthmd s03-fit03-weight-port-is-inherited-without-changing-the-model-value
  (equal (svex-env-lookup *s03-weight-rom-port* (s03-source-edge-environment prior pins common))
         (svex-env-lookup *s03-weight-rom-port* common))
  :hints (("Goal"
           :use ((:instance s03-extract-binds-its-first-model-key (keys *s03-common-config-keys*) (env common)))
           :in-theory (union-theories '(s03-source-edge-environment s03-source-config
                                        s03-prefix-for-nonweight-inputs-does-not-mask-the-weight-image
                                        svex-env-lookup-of-append svex-env-lookup-of-svex-env-extract
                                        binary-append acons car-cons cdr-cons
                                        (:e svarlist-fix) (:e svar-fix) (:e member-equal) (:e consp) (:e car))
                                       (theory 'minimal-theory))))))

(local (defthmd s03-fit03-weight-image-equals-the-shared-trained-image
  (equal (svex-env-lookup *s03-weight-rom-port* (s260-source-configuration))
         (s260-pin '("core" . "weight_rom") (s260-source-configuration)))
  :hints (("Goal" :in-theory (union-theories '(s260-pin (:e svar)) (theory 'minimal-theory))))))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm stories260k-fit03-the-configured-weight-port-clocks-the-trained-coefficient-from-every-legal-address
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((list en addr &) (s03-measured-paths *s03-weight-read-physical-paths* pre)))
    (implies (and (equal en 1) (natp addr) (< addr 260032))
      (equal (s03-measured-paths '(("core" . "weight_q")) post)
             (list (loghead 10 (nth addr (s260-trained-rom-words :weights)))))))
  :hints (("Goal"
           :use ((:instance s03-fit03-physical-weight-pre-read-selects-the-source-image
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-fit03-weight-port-is-inherited-without-changing-the-model-value
                            (common (s260-source-configuration)))
                 s03-fit03-weight-image-equals-the-shared-trained-image
                 (:instance s260-weight-read-or-hold
                            (en 1)
                            (a (cadr (s03-measured-paths *s03-weight-read-physical-paths*
                                                        (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                                prior pins (s260-source-configuration)))))))
                            (old (caddr (s03-measured-paths *s03-weight-read-physical-paths*
                                                          (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                                  prior pins (s260-source-configuration)))))))
                            (m (s260-pin '("core" . "weight_rom") (s260-source-configuration))))
                 (:instance s260-configured-weight-data
                            (a (cadr (s03-measured-paths *s03-weight-read-physical-paths*
                                                        (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                                prior pins (s260-source-configuration)))))))))
           :in-theory (union-theories '(s03-measured-paths s03-weight-clock-values s260-pin
                                        4vec-p-of-svex-env-lookup unsigned-byte-p integer-range-p natp
                                        (:e bitp) (:e expt) (:e pairlis$) (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
