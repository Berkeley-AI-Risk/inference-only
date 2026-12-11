(in-package "SV")
(include-book "source-pre-head-cache-plane-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-state-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-plane-saved-equations (prefix)
  (s03-cache-plane-clock-equations nil (s260-child-paths prefix *s260-cache-output-names*)))

(defund s03-cache-plane-saved-words (prefix saved)
  (svexlist-eval (s03-cache-plane-saved-equations prefix) saved))

(local (defund s03-cache-plane-next-saved-equations (prefix)
  (with-fast-alist *s03-head-composed-state-transition*
    (svexlist-rewrite-top
     (svexlist-subst (s03-cache-plane-saved-equations prefix) *s03-head-composed-state-transition*)))))

(local (defund s03-cache-plane-observes-saved-state-p (prefix)
  (let ((vars (svexlist-vars (s03-cache-plane-saved-equations prefix))))
    (and (equal (svarlist-fix vars) vars)
         (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))
         (s03-composed-core-term-lists-match-p
           (s03-cache-plane-output-equations prefix)
           (s03-cache-plane-next-saved-equations prefix))))))

(local (defun s03-all-cache-planes-observe-saved-state-p (prefixes)
  (if (endp prefixes) t
    (and (s03-cache-plane-observes-saved-state-p (car prefixes))
         (s03-all-cache-planes-observe-saved-state-p (cdr prefixes))))))

(local (defthmd s03-the-sixty-four-cache-plane-projections-read-saved-state
  (s03-all-cache-planes-observe-saved-state-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-cache-planes-observe-saved-state-p)
                                        (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-member-of-the-checked-cache-inventory-observes-saved-state
  (implies (and (member-equal prefix prefixes) (s03-all-cache-planes-observe-saved-state-p prefixes))
    (s03-cache-plane-observes-saved-state-p prefix))
  :hints (("Goal"
           :induct (s03-all-cache-planes-observe-saved-state-p prefixes)
           :in-theory (union-theories '(s03-all-cache-planes-observe-saved-state-p member-equal endp)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-cache-saved-projection-evaluates-the-high-clock-binding
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-cache-saved-projection-evaluates-the-low-clock-binding
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-cache-saved-projection-evaluates-the-rising-environment
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-cache-saved-projection-evaluates-the-high-clock-binding (updates *s03-service-low-state*))
                 s03-cache-saved-projection-evaluates-the-low-clock-binding
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose) acons binary-append
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-composed-cache-clock-evaluates-the-configured-successor
  (let ((env (s03-source-edge-environment prior pins common)))
    (equal (svex-alist-eval *s03-head-composed-state-transition* env)
           (mv-nth 0 (s03-configured-source-edge prior pins common))))
  :hints (("Goal"
           :use ((:instance s03-cache-saved-projection-evaluates-the-rising-environment
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-source-edge (:e svex-alist-compose)
                                        car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-cache-plane-memory-and-output-observe-the-old-and-new-saved-state
  (let ((env (s03-source-edge-environment prior pins common))
        (next (mv-nth 0 (s03-configured-source-edge prior pins common))))
    (implies (member-equal prefix (s260-cache-planes))
      (and (equal (svexlist-eval (s03-cache-plane-saved-equations prefix) env)
                  (s03-cache-plane-saved-words prefix prior))
           (equal (svexlist-eval (s03-cache-plane-output-equations prefix) env)
                  (s03-cache-plane-saved-words prefix next)))))
  :hints (("Goal"
           :use (s03-the-sixty-four-cache-plane-projections-read-saved-state
                 (:instance s03-each-member-of-the-checked-cache-inventory-observes-saved-state
                            (prefixes (s260-cache-planes)))
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs (s03-cache-plane-saved-equations prefix)))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s03-cache-plane-output-equations prefix))
                            (bs (s03-cache-plane-next-saved-equations prefix))
                            (env (s03-source-edge-environment prior pins common)))
                 s03-the-composed-cache-clock-evaluates-the-configured-successor)
           :in-theory (union-theories '(s03-cache-plane-observes-saved-state-p s03-cache-plane-saved-words
                                        s03-cache-plane-next-saved-equations return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
