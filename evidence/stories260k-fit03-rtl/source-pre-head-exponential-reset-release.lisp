(in-package "SV")
(include-book "source-pre-head-exponential-clock-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defconst *s03-exp-reset-range-key*
  (make-svar :name '("core" . "exp_range") :delay 1)))
(local (defconst *s03-exp-reset-index-fault-key*
  (make-svar :name '("core" "exponential" . "response_index_fault_q") :delay 1)))
(local (defconst *s03-exp-reset-valid-key*
  (make-svar :name '("core" "exponential" . "response_valid_q") :delay 1)))
(local (defconst *s03-exp-reset-keys*
  (list *s03-exp-reset-range-key* *s03-exp-reset-index-fault-key* *s03-exp-reset-valid-key*)))
(local (defconst *s03-exp-reset-next-expressions*
  (s03-lookup-equations *s03-exp-reset-keys* *s03-head-composed-state-transition*)))

(local (defund s03-exp-saved-reset-words (saved)
  (list (svex-env-lookup *s03-exp-reset-range-key* saved)
        (svex-env-lookup *s03-exp-reset-index-fault-key* saved)
        (svex-env-lookup *s03-exp-reset-valid-key* saved))))

(local (defthmd s03-the-exponential-reset-clock-binding-keeps-its-literal-clock
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-the-exponential-reset-low-clock-binding-is-the-clock-zero-environment
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-exponential-reset-transition-denotes-the-actual-work-clock
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-the-exponential-reset-low-clock-binding-is-the-clock-zero-environment
                 (:instance s03-the-exponential-reset-clock-binding-keeps-its-literal-clock
                            (updates *s03-service-low-state*))
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-low-clock*))
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge s03-engine-rising-env acons binary-append
                                        mv-nth car-cons cdr-cons (:e zp) (:e svex-alist-compose))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-exponential-reset-cells-read-the-actual-saved-successor
  (equal (svexlist-eval *s03-exp-reset-next-expressions* env)
         (s03-exp-saved-reset-words (mv-nth 0 (s03-work-edge env))))
  :hints (("Goal"
           :use s03-the-exponential-reset-transition-denotes-the-actual-work-clock
           :in-theory (union-theories '(s03-exp-saved-reset-words svex-env-lookup-of-svex-alist-eval
                                        svexlist-eval-of-cons svexlist-eval-nil (:e svex-lookup))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-rst-low-transition-zeros-all-three-exponential-response-registers
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-exp-reset-next-expressions* '(("rst_n" . 0)))
   '(0 0 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-asserted-pin-binds-the-exponential-reset-to-zero
  (s260-binding-agrees-p '(("rst_n" . 0)) (s03-source-edge-environment prior (list 0 rx) common))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment
                              acons svex-env-lookup-of-cons-split)))))

(local (defthmd s03-an-asserted-source-edge-clears-all-three-exponential-response-registers
  (equal (s03-exp-saved-reset-words
          (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (list 0 rx) common))))
         '(0 0 0))
  :hints (("Goal"
           :use (s03-the-rst-low-transition-zeros-all-three-exponential-response-registers
                 s03-the-asserted-pin-binds-the-exponential-reset-to-zero
                 (:instance s03-the-compiled-exponential-reset-cells-read-the-actual-saved-successor
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-exp-reset-next-expressions*) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-exp-reset-next-expressions* '(("rst_n" . 0))))
                            (ys '(0 0 0))
                            (env (s03-source-edge-environment prior (list 0 rx) common))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defconst *s03-exp-reset-release-bindings*
  (cons '("rst_n" . 1) (pairlis$ *s03-exp-reset-keys* '(0 0 0)))))
(local (defconst *s03-exp-reset-response-paths*
  '(("core" . "exp_valid") ("core" . "exp_fault") ("core" . "exp_range"))))

(local (defthmd s03-the-released-response-with-reset-saved-state-is-compiled-to-idle-safe
  (and (s03-known-measured-paths-p *s03-exp-reset-response-paths* *s03-work-probe-equations*)
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-work-low-equations *s03-exp-reset-response-paths*)
                                     *s03-exp-reset-release-bindings*)
        '(0 0 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-four-state-list-equal-p)
                                        (:e s260-specialize-expressions) (:e s03-work-low-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-released-clock-reads-the-zero-exponential-response-registers-after-reset
  (implies (and (equal (car pins) 1) (equal (s03-exp-saved-reset-words prior) '(0 0 0)))
    (s260-binding-agrees-p *s03-exp-reset-release-bindings*
                           (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-exp-saved-reset-words s260-binding-agrees-p s03-source-edge-environment
                                        s03-source-config svex-env-lookup-of-cons-split
                                        svex-env-lookup-of-append svex-env-lookup-of-svex-env-extract
                                        svex-env-boundp-of-svex-env-extract
                                        svex-env-boundp-of-cons-split svex-env-boundp-of-append
                                        acons car-cons cdr-cons cons-equal
                                        (:e svex-alist-keys) (:e member-equal) (:e equal) (:e endp)
                                        (:e svar-p) (:e svar-fix) (:e svarlist-fix) (:e 4vec-fix))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-real-reset-edge-establishes-an-idle-safe-exponential-response-at-next-release
  (b* ((before-reset (s03-source-edge-environment prior (list 0 rx) common))
       ((mv reset-state & &) (s03-work-edge before-reset))
       ((mv & released &) (s03-work-edge (s03-source-edge-environment reset-state next-pins common))))
    (implies (equal (car next-pins) 1)
      (and (equal (s03-head-contact "exp_valid" released) 0)
           (s03-exponential-response-safe-p released))))
  :hints (("Goal"
           :use (s03-an-asserted-source-edge-clears-all-three-exponential-response-registers
                 s03-the-released-response-with-reset-saved-state-is-compiled-to-idle-safe
                 (:instance s03-the-released-clock-reads-the-zero-exponential-response-registers-after-reset
                            (pins next-pins) (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                                             prior (list 0 rx) common)))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-exp-reset-response-paths*)
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (list 0 rx) common)))
                                  next-pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-low-equations *s03-exp-reset-response-paths*))
                            (bindings *s03-exp-reset-release-bindings*)
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (list 0 rx) common)))
                                  next-pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-work-low-equations *s03-exp-reset-response-paths*)
                                                              *s03-exp-reset-release-bindings*))
                            (ys '(0 0 0))
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (list 0 rx) common)))
                                  next-pins common))))
           :in-theory (union-theories '(s03-exponential-response-safe-p s03-measured-paths s03-head-contact
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp)
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
