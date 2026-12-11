(in-package "SV")
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(defthmd s03-the-fourteen-ordinary-bank-rows-use-their-exact-observer-fields
  (b* ((array (s03-ordinary-reference-bank-row bank))
       (model (assoc-equal bank *s14-model-banks*))
       (operand (assoc-equal bank *s14-operand-ports*))
       (addr (assoc-equal bank *s14-bank-address-ports*))
       (paths (s260-array-port-paths (car array))))
    (implies array
      (and model (not (nth 3 model))
           (not (member-equal bank '(:kc :vc :unobserved-enable)))
           (posp (cadr array))
           (equal (caddr operand) (cadr array))
           (equal (s260-array-q-key (car array)) (make-svar :name (cons "core" (cadr operand))))
           (equal (cadr paths) (cons "core" (cadr model)))
           (equal (caddr paths) (cons "core" (cadr addr)))
           (equal (cadddr paths) (cons "core" (caddr model)))
           (equal (car (cddddr paths)) (cons "core" (caddr addr)))
           (not (intersectp-equal (s03-output-keys paths)
                                  (svex-alist-keys *s03-extra-core-effect-probe-equations*))))))
  :hints (("Goal"
           :in-theory (e/d (s03-ordinary-reference-bank-row assoc-equal member-equal
                            (:e s260-array-port-paths) (:e s260-array-q-key) (:e s03-output-keys)
                            (:e svex-alist-keys) (:e intersectp-equal) (:e svar)
                            car-cons cdr-cons (:e equal) (:e posp))
                           (svex-env-lookup))
           :do-not-induct t)))

(local (defthmd s03-an-array-observer-path-vector-without-shadowing-is-the-original-vector
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s260-port-values paths (append (svex-alist-eval equations env) pre))
           (s260-port-values paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s260-port-values intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(defthmd s03-the-observed-ordinary-array-control-and-data-ports-are-the-original-work-ports
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (array (s03-ordinary-reference-bank-row bank))
       (paths (s260-array-port-paths (car array))))
    (implies array
      (and (equal (s260-port-values paths observed-pre) (s260-port-values paths pre))
           (equal (s260-port-values paths observed-post) (s260-port-values paths post)))))
  :hints (("Goal"
           :use (s03-the-fourteen-ordinary-bank-rows-use-their-exact-observer-fields
                 (:instance s03-an-array-observer-path-vector-without-shadowing-is-the-original-vector
                            (paths (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank))))
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-an-array-observer-path-vector-without-shadowing-is-the-original-vector
                            (paths (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank))))
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (s03-engine-rising-env env)) (pre (mv-nth 2 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
