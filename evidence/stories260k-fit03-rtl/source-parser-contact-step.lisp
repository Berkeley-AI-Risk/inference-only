(in-package "SV")
(include-book "source-packet-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-parser-input-and-state-paths* (append *s03-packet-inputs* '("pending_seed" "cached")))
(defconst *s03-parser-output-state-paths* (strip-cars *s03-parser-register-fields*))

(defund s03-update-observed-parser-state (inputs)
  (svexlist-eval *s03-parser-register-equations* (pairlis$ *s03-parser-input-and-state-paths* inputs)))

(local (defthmd s03-parser-bindings-evaluate-in-order
  (implies (and (svarlist-p keys) (<= (len keys) (len expressions)))
    (equal (svex-alist-eval (pairlis$ keys expressions) env)
           (pairlis$ keys (svexlist-eval expressions env))))
  :hints (("Goal" :induct (pairlis$ keys expressions)
           :in-theory (enable pairlis$ svex-alist-eval svexlist-eval)))))

(local (defthmd s03-evaluate-parser-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-source-parser-substitution-binds-the-whole-decoder-cut
  (equal (svexlist-eval *s03-service-packet-register-updates* env)
         (svexlist-eval *s03-parser-register-equations* (svex-alist-eval *s03-packet-update-substitution* env)))
  :hints (("Goal"
           :use ((:instance s03-evaluate-parser-substitution
                            (expressions *s03-parser-register-equations*)
                            (bindings *s03-packet-update-substitution*)))
           :in-theory (union-theories '((:e svexlist-subst) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-parser-registers-step-from-the-observed-source-inputs
  (let ((edge (s03-source-edge env)))
    (equal (s03-measured-paths *s03-parser-output-state-paths* (mv-nth 2 edge))
           (s03-update-observed-parser-state
            (s03-measured-paths *s03-parser-input-and-state-paths* (mv-nth 1 edge)))))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-cut-denotes-the-measured-register-updates
                 s03-source-parser-substitution-binds-the-whole-decoder-cut
                 (:instance s03-high-equations-denote-the-post-edge-source-probes (paths *s03-parser-output-state-paths*))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-parser-input-and-state-paths*))
                 (:instance s03-parser-bindings-evaluate-in-order
                            (keys *s03-parser-input-and-state-paths*)
                            (expressions (s03-service-low-equations *s03-parser-input-and-state-paths*))))
           :in-theory (union-theories '(s03-update-observed-parser-state (:e pairlis$) (:e svarlist-p) (:e len)
                                       (:e strip-cars) (:e s03-service-low-equations) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
