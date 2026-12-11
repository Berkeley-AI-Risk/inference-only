(in-package "SV")
(include-book "source-pre-head-exponential-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

(local (defconst *s03-exponential-response-state-forms*
  (s03-work-low-equations *s03-physical-exp-core-paths*)))

(local (defconst *s03-exponential-response-next-state-forms*
  (with-fast-alist *s03-head-composed-state-transition*
    (svexlist-rewrite-top
     (svexlist-compose *s03-exponential-response-state-forms* *s03-head-composed-state-transition*)))))

(local (defconst *s03-exponential-response-state-keys* (svexlist-vars *s03-exponential-response-state-forms*)))

(local (defthmd s03-the-compiled-exponential-response-has-only-saved-register-and-configuration-inputs
  (and (subsetp-equal *s03-exponential-response-state-keys*
                      (cons "rst_n" (append (svex-alist-keys (car *s03-machine*)) *s03-fixed-config-keys*)))
       (not (intersectp-equal *s03-exponential-response-state-keys* '("clk" "uart_rx")))
       (not (member-equal "rst_n" (svex-alist-keys (car *s03-machine*))))
       (not (intersectp-equal (svex-alist-keys (car *s03-machine*)) *s03-fixed-config-keys*))
       (equal (svarlist-fix (svex-alist-keys (car *s03-machine*))) (svex-alist-keys (car *s03-machine*)))
       (equal (svarlist-fix *s03-common-config-keys*) *s03-common-config-keys*)
       (s03-known-measured-paths-p *s03-physical-exp-core-paths* *s03-work-probe-equations*))
  :hints (("Goal"
           :in-theory (union-theories '((:e svex-alist-keys) (:e car) (:e cons) (:e append) (:e subsetp-equal)
                                        (:e member-equal) (:e svarlist-fix)
                                        (:e intersectp-equal) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defconst *s03-exponential-carry-released-binding* '(("rst_n" . 1))))

(local (defthmd s03-the-compiled-exponential-response-next-state-projection-passes-when-released
  (s03-core-probe-miters-pass-p
    (s260-specialize-expressions (s03-work-high-equations *s03-physical-exp-core-paths*)
                                 *s03-exponential-carry-released-binding*)
    (s260-specialize-expressions *s03-exponential-response-next-state-forms*
                                 *s03-exponential-carry-released-binding*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-work-high-equations) (:e s03-core-probe-miters-pass-p)
                                        (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-configured-released-exponential-clock-provides-the-high-reset-input
  (implies (equal (car pins) 1)
    (s260-binding-agrees-p *s03-exponential-carry-released-binding*
                           (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment
                              svex-env-lookup-of-cons-split)))))

(local (defthmd s03-the-released-exponential-post-projection-uses-the-next-state-forms
  (implies (s260-binding-agrees-p *s03-exponential-carry-released-binding* env)
    (equal (svexlist-eval (s03-work-high-equations *s03-physical-exp-core-paths*) env)
           (svexlist-eval *s03-exponential-response-next-state-forms* env)))
  :hints (("Goal"
           :use (s03-the-compiled-exponential-response-next-state-projection-passes-when-released
                 (:instance s03-core-probe-miters-denote
                            (xs (s260-specialize-expressions (s03-work-high-equations *s03-physical-exp-core-paths*)
                                                           *s03-exponential-carry-released-binding*))
                            (ys (s260-specialize-expressions *s03-exponential-response-next-state-forms*
                                                           *s03-exponential-carry-released-binding*)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-high-equations *s03-physical-exp-core-paths*))
                            (bindings *s03-exponential-carry-released-binding*))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-exponential-response-next-state-forms*)
                            (bindings *s03-exponential-carry-released-binding*)))
           :in-theory (union-theories '((:e s03-work-high-equations) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-exponential-clock-evaluation-prepends-the-high-clock-constant
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-exponential-low-clock-binding-evaluates-to-zero
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-exponential-response-rebinding-uses-the-actual-source-successor
  (equal (svex-alist-eval *s03-head-composed-state-transition* env)
         (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-the-exponential-low-clock-binding-evaluates-to-zero
                 (:instance s03-the-exponential-clock-evaluation-prepends-the-high-clock-constant
                            (updates *s03-service-low-state*))
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*))
                            (subst *s03-head-cursor-rising-clock-bindings*))
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*))
                            (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-work-edge s03-engine-rising-env
                                        (:e svex-alist-compose) acons binary-append mv-nth
                                        car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-exponential-response-rebinding-evaluates-on-the-new-saved-and-old-fixed-inputs
  (equal (svexlist-eval *s03-exponential-response-next-state-forms* env)
         (svexlist-eval *s03-exponential-response-state-forms*
                        (append (mv-nth 0 (s03-work-edge env)) env)))
  :hints (("Goal"
           :use (s03-the-exponential-response-rebinding-uses-the-actual-source-successor
                 (:instance svexlist-rewrite-top-correct
                            (x (svexlist-compose *s03-exponential-response-state-forms*
                                                 *s03-head-composed-state-transition*))
                            (verbosep nil))
                 (:instance svexlist-eval-of-svexlist-compose
                            (x *s03-exponential-response-state-forms*) (a *s03-head-composed-state-transition*)))
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-compose))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (make-event
  `(defthmd s03-an-exponential-response-variable-is-one-of-the-compiled-support-keys
     (implies (member-equal (svar-fix key) *s03-exponential-response-state-keys*)
       (or ,@(loop$ for input in *s03-exponential-response-state-keys*
                    collect `(equal (svar-fix key) ',input))))
     :hints (("Goal"
              :in-theory (union-theories '(member-equal) (theory 'minimal-theory)))))))

(local (defthmd s03-every-exponential-response-input-agrees-on-consecutive-source-clock-edges
  (b* ((env (s03-source-edge-environment prior pins common))
       (next (mv-nth 0 (s03-work-edge env))))
    (implies (and (member-equal (svar-fix key) *s03-exponential-response-state-keys*)
                  (equal (car pins) (car next-pins)))
      (equal (svex-env-lookup key (append next env))
             (svex-env-lookup key (s03-source-edge-environment next next-pins common)))))
  :hints (("Goal"
           :use (s03-an-exponential-response-variable-is-one-of-the-compiled-support-keys)
           :in-theory (union-theories '(s03-work-edge s03-source-edge-environment
                                        s03-source-config svex-env-boundp-of-append
                                        svex-env-boundp-of-cons-split
                                        svex-env-lookup-of-append svex-env-lookup-of-cons-split
                                        svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-svex-env-extract
                                        svex-env-boundp-of-svex-env-extract
                                        svex-lookup-iff-member-svex-alist-keys
                                        acons car-cons cdr-cons mv-nth
                                        (:e member-equal) (:e svex-lookup)
                                        (:e zp) (:e svar-fix) (:e equal) (:e svarlist-fix) (:e svex-alist-keys))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-exponential-response-evaluates-equally-in-both-successive-clock-environments
  (b* ((env (s03-source-edge-environment prior pins common))
       (next (mv-nth 0 (s03-work-edge env)))
       (old-plus-next (append next env))
       (resampled (s03-source-edge-environment next next-pins common)))
    (implies (equal (car pins) (car next-pins))
      (equal (svexlist-eval *s03-exponential-response-state-forms* old-plus-next)
             (svexlist-eval *s03-exponential-response-state-forms* resampled))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-exponential-response-state-forms*)
                            (env1 (append (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                          (s03-source-edge-environment prior pins common)))
                            (env2 (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                    next-pins common)))
                 (:instance s03-every-exponential-response-input-agrees-on-consecutive-source-clock-edges
                            (key (svex-envs-disagree-witness
                                   *s03-exponential-response-state-keys*
                                   (append (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                           (s03-source-edge-environment prior pins common))
                                   (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                     next-pins common)))))
           :in-theory (union-theories '(svex-envs-agree-by-witness (:e svarlist-fix) (:e svexlist-vars))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-exponential-response-measured-after-an-edge-is-the-next-clock-response
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next & post) (s03-work-edge env))
       ((mv & subsequent &) (s03-work-edge (s03-source-edge-environment next next-pins common))))
    (implies (and (equal (car pins) 1) (equal (car next-pins) 1))
      (equal (s03-measured-paths *s03-physical-exp-core-paths* post)
             (s03-measured-paths *s03-physical-exp-core-paths* subsequent))))
  :hints (("Goal"
           :use (s03-the-compiled-exponential-response-has-only-saved-register-and-configuration-inputs
                 s03-the-configured-released-exponential-clock-provides-the-high-reset-input
                 (:instance s03-the-released-exponential-post-projection-uses-the-next-state-forms
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-physical-exp-core-paths*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-physical-exp-core-paths*)
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
                                   next-pins common)))
                 (:instance s03-exponential-response-rebinding-evaluates-on-the-new-saved-and-old-fixed-inputs
                            (env (s03-source-edge-environment prior pins common)))
                 s03-the-exponential-response-evaluates-equally-in-both-successive-clock-environments)
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-work-high-equations))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
