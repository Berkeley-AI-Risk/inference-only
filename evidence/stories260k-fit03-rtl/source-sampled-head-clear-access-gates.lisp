(in-package "SV")
(include-book "source-sampled-parked-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; The immediate copy may issue or retire a logit write. The UART tape
; write and the two iterative engines are checked at their own boundaries.
(defconst *s03-head-clear-unrelated-access-paths*
  (set-difference-equal *s03-parked-core-observed-gate-paths*
                        '(("core" . "issue") ("core" . "store") ("core" . "logit_we"))))

(local (defconst *s03-head-clear-pc-expression* (car (s03-work-low-equations '(("core" . "pc"))))))
(local (defconst *s03-head-clear-access-checks* (s03-work-low-equations *s03-head-clear-unrelated-access-paths*)))

(local (defconst *s03-head-clear-pc-guard*
  (svex-call 'bitand (list 1 (svex-call '=== (list *s03-head-clear-pc-expression* 98))))))

(local (defconst *s03-head-clear-extra-access-conflict*
  (s03-command-with-nonzero-observation *s03-head-clear-pc-guard* *s03-head-clear-access-checks*)))

(local (make-event
  (s260-lrat-equality-event '*s03-head-clear-extra-access-proof* *s03-head-clear-extra-access-conflict* 0)))

(local (defthmd s03-the-compiled-pc-guard-is-true-when-the-measured-program-counter-is-98
  (implies (equal (svex-eval expr env) 98)
    (equal (svex-eval (svex-call 'bitand (list 1 (svex-call '=== (list expr 98)))) env) 1))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-of-svex-call svexlist-eval svex-eval-of-quoted
                            svex-apply 4vec-=== bool->vec 2vec 4vec-bitand)
                           (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-the-clear-observer-access-miter-checks-against-all-the-listed-source-probes
  (and (s03-known-measured-paths-p '(("core" . "pc")) *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-head-clear-unrelated-access-paths* *s03-work-probe-equations*)
       (s260-checked-equality-p *s03-head-clear-extra-access-conflict* 0 *s03-head-clear-extra-access-proof*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-single-observed-core-pc-vector-selects-the-head-pc-contact
  (equal (s03-measured-paths '(("core" . "pc")) pre) (list (s03-head-contact "pc" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-single-clear-pc-equation-returns-its-one-word-vector
  (equal (svexlist-eval (s03-work-low-equations '(("core" . "pc"))) env)
         (list (svex-eval *s03-head-clear-pc-expression* env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil (:e s03-work-low-equations))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-at-the-physical-logit-clear-pc-the-observer-has-no-unrelated-access-enables
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-head-contact "pc" pre) 98)
      (equal (s03-measured-paths *s03-head-clear-unrelated-access-paths* pre)
             (repeat (len *s03-head-clear-unrelated-access-paths*) 0))))
  :hints (("Goal"
           :use (s03-the-clear-observer-access-miter-checks-against-all-the-listed-source-probes
                 s03-evaluating-the-single-clear-pc-equation-returns-its-one-word-vector
                 (:instance s03-the-compiled-pc-guard-is-true-when-the-measured-program-counter-is-98
                            (expr *s03-head-clear-pc-expression*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '(("core" . "pc"))))
                 (:instance s03-the-single-observed-core-pc-vector-selects-the-head-pc-contact
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-head-clear-unrelated-access-paths*))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-head-clear-pc-guard*) (checks *s03-head-clear-access-checks*)
                            (proof *s03-head-clear-extra-access-proof*)))
           :in-theory (union-theories '(cons-equal car-cons cdr-cons (:e equal) (:e svex-call)
                                        (:e s03-work-low-equations) (:e s03-known-measured-paths-p)
                                        (:e s03-command-with-nonzero-observation) (:e repeat) (:e len))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
