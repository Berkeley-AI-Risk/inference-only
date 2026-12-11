(in-package "SV")
(include-book "source-pre-head-exponential-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-checked-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-exponential-range-low-paths*
  '(("core" . "rst_n") ("core" . "cancel") ("core" . "exp_fault") ("core" . "exp_range"))))
(local (defconst *s03-exponential-range-high-paths* '(("core" . "exp_range"))))

(local (defund s03-exponential-range-safe-guard (rst cancel fault range req index)
  (b* ((released (svex-call 'bitand (list (svex-call '=== (list rst 1)) (svex-call '=== (list cancel 0)))))
       (response-ok (svex-call 'bitand (list (svex-call '=== (list fault 0)) (svex-call '=== (list range 0)))))
       (index-ok (svex-call '=== (list (svex-call '< (list 4096 index)) 0)))
       (request-ok (svex-call 'bitand (list (svex-call '=== (list req 1)) index-ok)))
       (idle-or-request-ok (svex-call 'bitor (list (svex-call '=== (list req 0)) request-ok))))
    (svex-call 'bitand (list released (svex-call 'bitand (list response-ok idle-or-request-ok)))))))

(local (defconst *s03-exponential-range-guarded-next*
  (b* (((list rst cancel fault range) (s03-work-low-equations *s03-exponential-range-low-paths*))
       (inputs (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
    (svex-call '? (list (s03-exponential-range-safe-guard rst cancel fault range (car inputs) (cadr inputs))
                       (car (s03-work-high-equations *s03-exponential-range-high-paths*))
                       0)))))

(local (make-event
  (s260-lrat-equality-event '*s03-exponential-range-proof* *s03-exponential-range-guarded-next* 0)))

(local (defthmd s03-the-guarded-exponential-range-check-passes-for-the-exact-source
  (and (s260-checked-equality-p *s03-exponential-range-guarded-next* 0 *s03-exponential-range-proof*)
       (s03-known-measured-paths-p *s03-exponential-range-low-paths* *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-exponential-range-high-paths* *s03-work-probe-equations*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-checked-equality-p) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-range-guard-is-true-on-a-safe-response-and-an-in-range-request
  (implies (and (equal (svex-eval rst env) 1) (equal (svex-eval cancel env) 0)
                (equal (svex-eval fault env) 0) (equal (svex-eval range env) 0)
                (or (equal (svex-eval req env) 0)
                    (and (equal (svex-eval req env) 1)
                         (natp (svex-eval index env)) (<= (svex-eval index env) 4096))))
    (equal (svex-eval (s03-exponential-range-safe-guard rst cancel fault range req index) env) -1))
  :hints (("Goal"
           :cases ((equal (svex-eval req env) 0))
           :in-theory (e/d (s03-exponential-range-safe-guard svex-eval-of-svex-call svex-apply
                            4veclist-nth-safe 4veclist-fix 4vec-=== 4vec-< 4vec-bitand 4vec-bitor
                            3vec-bitand 3vec-bitor 3vec-fix 4vec-fix 4vec 4vec->upper 4vec->lower
                            2vec-p 2vec->val bool->vec)
                           (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-an-asserted-exponential-safety-guard-denotes-its-range-branch
  (implies (equal (svex-eval guard env) -1)
    (equal (svex-eval (svex-call '? (list guard branch 0)) env) (svex-eval branch env)))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-of-svex-call svex-apply 4veclist-nth-safe 4veclist-fix nth
                            4vec-? 3vec-?)
                           (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-the-exponential-zero-expression-denotes-zero
  (equal (svex-eval 0 env) 0)
  :hints (("Goal" :in-theory (enable svex-eval)))))

(defthmd s03-a-released-exponential-clock-with-safe-prior-response-and-request-keeps-the-range-clear
  (b* (((mv & pre post) (s03-work-edge env))
       (inputs (s03-physical-exp-input-values env))
       (req (car inputs))
       (index (cadr inputs)))
    (implies (and (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-head-contact "exp_fault" pre) 0)
                  (equal (s03-head-contact "exp_range" pre) 0)
                  (or (equal req 0) (and (equal req 1) (natp index) (<= index 4096))))
      (equal (s03-head-contact "exp_range" post) 0)))
  :hints (("Goal"
           :use (s03-the-guarded-exponential-range-check-passes-for-the-exact-source
                 (:instance s260-lrat-svex-equality
                            (a *s03-exponential-range-guarded-next*) (b 0) (proof *s03-exponential-range-proof*))
                 (:instance s03-the-exponential-range-guard-is-true-on-a-safe-response-and-an-in-range-request
                            (rst (car (s03-work-low-equations *s03-exponential-range-low-paths*)))
                            (cancel (cadr (s03-work-low-equations *s03-exponential-range-low-paths*)))
                            (fault (caddr (s03-work-low-equations *s03-exponential-range-low-paths*)))
                            (range (cadddr (s03-work-low-equations *s03-exponential-range-low-paths*)))
                            (req (car (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
                            (index (cadr (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-exponential-range-low-paths*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-exponential-range-high-paths*))
                 (:instance s03-an-asserted-exponential-safety-guard-denotes-its-range-branch
                            (guard (s03-exponential-range-safe-guard
                                     (car (s03-work-low-equations *s03-exponential-range-low-paths*))
                                     (cadr (s03-work-low-equations *s03-exponential-range-low-paths*))
                                     (caddr (s03-work-low-equations *s03-exponential-range-low-paths*))
                                     (cadddr (s03-work-low-equations *s03-exponential-range-low-paths*))
                                     (car (s03-exponential-pre-equations *s03-physical-exp-input-paths*))
                                     (cadr (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
                            (branch (car (s03-work-high-equations *s03-exponential-range-high-paths*)))))
           :in-theory (union-theories '(s03-physical-exp-input-values s03-measured-paths s03-head-contact
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        s03-the-exponential-zero-expression-denotes-zero
                                        (:e s03-work-low-equations) (:e s03-work-high-equations)
                                        (:e s03-exponential-pre-equations) (:e s03-exponential-range-safe-guard)
                                        (:e svex-call) (:e endp) (:e svar) (:e equal)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
