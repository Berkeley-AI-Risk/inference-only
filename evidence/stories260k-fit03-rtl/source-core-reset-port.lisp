(in-package "SV")
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-compiled-core-reset-input-is-the-service-reset-pin
  (and (s03-known-measured-paths-p '(("core" . "rst_n")) *s03-work-probe-equations*)
       (s03-four-state-list-equal-p
        (s03-work-low-equations '(("core" . "rst_n")))
        (list (svex-call 'concat (list 1 "rst_n" 0)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s03-four-state-list-equal-p) (:e svex-call))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-configured-source-environment-reads-the-binary-reset-pin
  (implies (bitp (car pins))
    (equal (svexlist-eval (list (svex-call 'concat (list 1 "rst_n" 0)))
                          (s03-source-edge-environment prior pins common))
           (list (car pins))))
  :hints (("Goal"
           :cases ((equal (car pins) 1))
           :in-theory (e/d (s03-source-edge-environment svexlist-eval svex-eval svex-apply svex-env-fastlookup
                            svex-env-lookup-of-cons-split bitp)
                           (svex-env-lookup svex-env-extract s03-source-config))))))

(defthm stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
  (implies (bitp (car pins))
    (equal (s03-head-contact "rst_n"
                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
           (car pins)))
  :hints (("Goal"
           :use (s03-the-compiled-core-reset-input-is-the-service-reset-pin
                 s03-a-configured-source-environment-reads-the-binary-reset-pin
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths '(("core" . "rst_n"))) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-low-equations '(("core" . "rst_n"))))
                            (ys (list (svex-call 'concat (list 1 "rst_n" 0))))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) (:e svex-call) cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
