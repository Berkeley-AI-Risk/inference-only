(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-seed-contact-input-paths*
  (append '("rst_n" "clear" "seed_write" "pending_seed" ("sampler" . "phase") ("sampler" . "row"))
          *s03-sampler-seed-paths*))

(defconst *s03-seed-contact-input-keys*
  (append '("rst_n" "clear" "seed_write" "seed_in")
          (s03-delay-keys (append '("phase" "row") *s03-seed-fields*))))

(defund s03-seed-clock-contact-values (inputs)
  (svexlist-eval *s03-seed-equations* (pairlis$ *s03-seed-contact-input-keys* inputs)))

(local (defthmd s03-seed-bindings-evaluate-in-order
  (implies (and (svarlist-p keys) (<= (len keys) (len values)))
    (equal (svex-alist-eval (pairlis$ keys values) env)
           (pairlis$ keys (svexlist-eval values env))))
  :hints (("Goal" :induct (pairlis$ keys values)
           :in-theory (enable pairlis$ svex-alist-eval svexlist-eval)))))

(local (defthmd s03-evaluate-source-seed-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst local bindings)) env)
         (svexlist-eval local (svex-alist-eval bindings env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-source-seed-composition-has-no-unbound-local-contacts
  (equal (svexlist-eval *s03-sampler-seed-composed* env)
         (svexlist-eval *s03-seed-equations* (svex-alist-eval *s03-sampler-seed-substitution* env)))
  :hints (("Goal"
           :use ((:instance s03-evaluate-source-seed-substitution
                            (local *s03-seed-equations*) (bindings *s03-sampler-seed-substitution*)))
           :in-theory (union-theories '((:e svexlist-subst) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-post-edge-seed-and-rng-words-use-the-measured-inputs
  (let ((edge (s03-source-edge env)))
    (equal (s03-measured-paths *s03-sampler-seed-paths* (mv-nth 2 edge))
           (s03-seed-clock-contact-values
            (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 edge)))))
  :hints (("Goal"
           :use (stories260k-fit03-source-service-seed-registers-use-the-sampler-next-state-equations
                 s03-source-seed-composition-has-no-unbound-local-contacts
                 (:instance s03-high-equations-denote-the-post-edge-source-probes (paths *s03-sampler-seed-paths*))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-seed-contact-input-paths*))
                 (:instance s03-seed-bindings-evaluate-in-order
                            (keys *s03-seed-contact-input-keys*)
                            (values (s03-service-low-equations *s03-seed-contact-input-paths*))))
           :in-theory (union-theories '(s03-seed-clock-contact-values (:e pairlis$) (:e svarlist-p) (:e len)
                                       (:e s03-service-low-equations) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
