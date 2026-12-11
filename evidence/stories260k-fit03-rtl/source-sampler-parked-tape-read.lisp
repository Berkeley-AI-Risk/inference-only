(in-package "SV")
(include-book "source-core-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-idle-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-physical-read-enable-cut-specializes-to-zero-with-inactive-core
  (and (s03-pre-probe-cut-p *s03-core-tape-fetch-inputs* *s03-core-tape-fetch-input-paths*
                            *s03-core-tape-fetch-output-paths* *s03-core-tape-fetch-equations*)
       (equal (s260-specialize-expressions (list (car *s03-core-tape-fetch-equations*)) '(("live" . 0)))
              '(0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-physical-tape-read-enable-input-is-the-observed-output-of-the-core
  (and (equal (svex-env-lookup "re" (s03-measured-tape-primitive-inputs pre))
              (car (s03-measured-paths *s03-core-tape-fetch-output-paths* pre)))
       (equal (car (s03-measured-paths *s03-core-tape-fetch-input-paths* pre))
              (s03-head-contact "live" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths s03-head-contact
                            svex-env-lookup-of-cons-split pairlis$ 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-observed-tape-read-environment-binds-the-inactive-core
  (implies (equal (s03-head-contact "live" pre) 0)
    (s260-binding-agrees-p '(("live" . 0))
      (pairlis$ *s03-core-tape-fetch-inputs* (s03-measured-paths *s03-core-tape-fetch-input-paths* pre))))
  :hints (("Goal"
           :use (s03-the-physical-tape-read-enable-input-is-the-observed-output-of-the-core)
           :in-theory (e/d (s260-binding-agrees-p pairlis$ svex-env-lookup-of-cons-split
                            s03-measured-paths s03-head-contact)
                           (svex-env-lookup))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-parked-core-disables-the-actual-tape-read-port-even-at-sampler-completion
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-head-contact "busy" pre) 0)
      (equal (svex-env-lookup "re" (s03-measured-tape-primitive-inputs pre)) 0)))
  :hints (("Goal"
           :use (s03-the-physical-read-enable-cut-specializes-to-zero-with-inactive-core
                 s03-zero-measured-core-busy-or-reset-inhibits-its-live-and-store-contacts
                 (:instance s03-the-physical-tape-read-enable-input-is-the-observed-output-of-the-core
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-observed-tape-read-environment-binds-the-inactive-core
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-tape-fetch-inputs*) (inputs *s03-core-tape-fetch-input-paths*)
                            (outputs *s03-core-tape-fetch-output-paths*) (expressions *s03-core-tape-fetch-equations*))
                 (:instance s260-specialized-expressions-denote
                            (xs (list (car *s03-core-tape-fetch-equations*)))
                            (bindings '(("live" . 0)))
                            (env (pairlis$ *s03-core-tape-fetch-inputs*
                                   (s03-measured-paths *s03-core-tape-fetch-input-paths*
                                     (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        car-cons cdr-cons cons-equal (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
