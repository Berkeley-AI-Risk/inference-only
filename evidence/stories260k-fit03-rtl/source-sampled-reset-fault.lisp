(in-package "SV")
(include-book "source-head-fault-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-fault-register-is-a-saved-contact-cleared-by-reset
  (and (s03-contact-saved-state-check-p *s03-sticky-fault-paths*)
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-work-high-equations *s03-sticky-fault-paths*) '(("rst_n" . 0)))
        '(0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p) (:e s03-four-state-list-equal-p)
                                        (:e s260-specialize-expressions) (:e s03-work-high-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reset-pins-bind-the-fault-specialization-input
  (s260-binding-agrees-p '(("rst_n" . 0)) (s03-source-edge-environment prior (list 0 rx) common))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment acons svex-env-lookup-of-cons-split)))))

(defthmd s03-the-first-effective-reset-clears-the-saved-core-fault
  (equal (s03-core-saved-fault (mv-nth 0 (s03-work-edge
                    (s03-source-edge-environment prior (list 0 rx) common))))
         0)
  :hints (("Goal"
           :use (s03-the-fault-register-is-a-saved-contact-cleared-by-reset
                 s03-the-reset-pins-bind-the-fault-specialization-input
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sticky-fault-paths*) (pins (list 0 rx)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-sticky-fault-paths*)
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-high-equations *s03-sticky-fault-paths*)) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-work-high-equations *s03-sticky-fault-paths*)
                                                             '(("rst_n" . 0))))
                            (ys '(0)) (env (s03-source-edge-environment prior (list 0 rx) common))))
           :in-theory (union-theories '(s03-core-saved-fault car-cons
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e s03-work-high-equations) (:e s03-known-measured-paths-p)
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
