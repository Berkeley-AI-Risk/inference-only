(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-edge-prefix (pins common)
  (list* (cons "rst_n" (car pins)) (cons "uart_rx" (cadr pins)) (s03-source-config common)))

(local (defthmd s03-fixed-prefix-extracts-only-allowed-configuration-inputs
  (equal (acl2::alist-keys (s03-edge-prefix pins common))
         (list* "rst_n" "uart_rx" *s03-sampler-rom-key* (svarlist-fix *s03-common-config-keys*)))
  :hints (("Goal" :in-theory (enable s03-edge-prefix s03-source-config acl2::alist-keys acons)))))

(local (defthmd s03-split-configuration-and-saved-state-in-the-edge-environment
  (equal (s03-source-edge-environment prior pins common)
         (append (s03-edge-prefix pins common) (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-edge-environment s03-edge-prefix binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-env-key-is-bound-when-in-alist
  (iff (svex-env-boundp key env) (member-equal (svar-fix key) (acl2::alist-keys env)))
  :hints (("Goal" :in-theory (enable svex-env-boundp acl2::alist-keys-member-hons-assoc-equal)))))

(local (defthmd s03-env-append-keeps-disjoint-saved-bindings
  (implies (not (intersectp-equal (svarlist-fix keys) (acl2::alist-keys prefix)))
    (svex-envs-agree keys (append prefix saved) saved))
  :hints (("Goal" :induct (svex-envs-agree keys prefix saved)
           :in-theory (enable svex-envs-agree s03-env-key-is-bound-when-in-alist svarlist-fix)))))

(local (defthmd s03-eval-saved-bindings-is-unchanged-by-disjoint-prefix
  (implies (not (intersectp-equal (svarlist-fix (svexlist-vars xs)) (acl2::alist-keys prefix)))
    (equal (svexlist-eval xs (append prefix saved)) (svexlist-eval xs saved)))
  :hints (("Goal"
           :use ((:instance s03-env-append-keeps-disjoint-saved-bindings (keys (svexlist-vars xs)))
                 (:instance svexlist-eval-when-envs-agree (x xs) (env1 (append prefix saved)) (env2 saved)))
           :in-theory (theory 'minimal-theory)))))

(defthmd s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
  (let ((variables (svexlist-vars xs)))
    (implies (and (equal (svarlist-fix variables) variables)
                  (subsetp-equal variables (svarlist-fix (svex-alist-keys (car *s03-machine*))))
                  (not (intersectp-equal variables (list* "rst_n" "uart_rx" *s03-fixed-config-keys*))))
      (equal (svexlist-eval xs (s03-source-edge-environment prior pins common)) (svexlist-eval xs prior))))
  :hints (("Goal"
           :use ((:instance s03-eval-saved-bindings-is-unchanged-by-disjoint-prefix
                            (prefix (s03-edge-prefix pins common))
                            (saved (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior)))
                 (:instance svexlist-eval-extract-var-superset
                            (x xs) (vars (svex-alist-keys (car *s03-machine*))) (env prior))
                 s03-split-configuration-and-saved-state-in-the-edge-environment)
           :in-theory (union-theories '(s03-fixed-prefix-extracts-only-allowed-configuration-inputs
                                        (:e svarlist-fix) (:e svex-alist-keys) (:e cons))
                                      (theory 'minimal-theory)))))

(defthmd s03-configured-edge-reads-the-authenticated-sampler-rom
  (equal (svex-env-lookup *s03-sampler-rom-key* (s03-source-edge-environment prior pins common))
         acl2::*s03-packed-sampling-image*)
  :hints (("Goal" :in-theory (e/d (s03-source-edge-environment s03-source-config svex-env-lookup)
                                  (svex-env-extract)))))
