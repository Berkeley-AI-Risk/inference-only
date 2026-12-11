(in-package "SV")
(include-book "source-sampler-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-sampler-local-clock (saved inputs rom)
  (let ((env (append (pairlis$ *s03-sampler-control-inputs* inputs)
                     (acons "exp_rom" rom (pairlis$ (s03-delay-keys *s03-sampler-storage-names*) saved)))))
    (svexlist-eval *s03-sampler-source-local-next* env)))

(local (defthmd s03-sampler-evaluate-bindings-in-order
  (implies (and (svarlist-p keys) (<= (len keys) (len expressions)))
    (equal (svex-alist-eval (pairlis$ keys expressions) env)
           (pairlis$ keys (svexlist-eval expressions env))))
  :hints (("Goal" :induct (pairlis$ keys expressions)
           :in-theory (enable pairlis$ svex-alist-eval svexlist-eval)))))

(local (defthmd s03-sampler-local-rom-variable-denotes-the-configured-source-input
  (equal (svex-alist-eval (acons "exp_rom" *s03-sampler-rom-key* rest) env)
         (acons "exp_rom" (svex-env-lookup *s03-sampler-rom-key* env) (svex-alist-eval rest env)))
  :hints (("Goal"
           :in-theory (enable svex-alist-eval svex-alist-eval-aux svex-eval svex-kind svex-var->name)))))

(defthm stories260k-fit03-service-sampler-clock-uses-observed-inputs-and-saved-data
  (equal (s03-service-sampler-state (mv-nth 0 (s03-source-edge env)))
         (s03-sampler-local-clock
          (s03-service-sampler-state env)
          (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 (s03-source-edge env)))
          (svex-env-lookup *s03-sampler-rom-key* env)))
  :hints (("Goal"
           :use (stories260k-fit03-actual-service-next-state-is-the-local-sampler-state-update
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-sampler-service-paths*))
                 (:instance s03-sampler-evaluate-bindings-in-order
                            (keys *s03-sampler-control-inputs*)
                            (expressions (s03-service-low-equations *s03-sampler-service-paths*)))
                 (:instance s03-sampler-evaluate-bindings-in-order
                            (keys (s03-delay-keys *s03-sampler-storage-names*))
                            (expressions *s03-source-sampler-state-expressions*))
                 (:instance s03-sampler-local-rom-variable-denotes-the-configured-source-input
                            (rest (pairlis$ (s03-delay-keys *s03-sampler-storage-names*)
                                            *s03-source-sampler-state-expressions*)))
                 (:instance svex-alist-eval-of-append
                            (a (pairlis$ *s03-sampler-control-inputs*
                                         (s03-service-low-equations *s03-sampler-service-paths*)))
                            (b (acons "exp_rom" *s03-sampler-rom-key*
                                     (pairlis$ (s03-delay-keys *s03-sampler-storage-names*)
                                              *s03-source-sampler-state-expressions*)))))
           :in-theory (union-theories '(s03-sampler-local-clock s03-service-sampler-state (:e pairlis$)
                                       (:e s03-delay-keys) (:e s03-service-low-equations) (:e svarlist-p) (:e len)
                                       (:e acons) (:e append) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
