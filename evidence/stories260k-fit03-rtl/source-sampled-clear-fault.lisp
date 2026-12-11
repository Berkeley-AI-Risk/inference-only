(in-package "SV")
(include-book "source-sampled-clear-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-fault-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-clear-saved-fault-expression*
  (s03-clear-with-nonzero-observation (s03-work-high-equations *s03-sticky-fault-paths*))))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-saved-fault-certificate* *s03-clear-saved-fault-expression* 0)))

(local (defthmd s03-the-post-fault-contact-is-checked-and-carried-to-the-next-saved-state
  (and (s260-checked-equality-p *s03-clear-saved-fault-expression* 0 *s03-clear-saved-fault-certificate*)
       (s03-contact-saved-state-check-p *s03-sticky-fault-paths*)
       (equal (len (s03-work-high-equations *s03-sticky-fault-paths*)) 1))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p) (:e len) (:e equal)
                                        (:e s03-work-high-equations) (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-measured-clear-clock-resets-the-saved-core-fault
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (equal (s260-pin "clear" pre) 1)
      (equal (s03-core-saved-fault next) 0)))
  :hints (("Goal"
           :use (s03-the-post-fault-contact-is-checked-and-carried-to-the-next-saved-state
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions (s03-work-high-equations *s03-sticky-fault-paths*))
                            (proof *s03-clear-saved-fault-certificate*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-sticky-fault-paths*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sticky-fault-paths*)))
           :in-theory (union-theories '(s03-core-saved-fault car-cons (:e s03-known-measured-paths-p)
                                        (:e len) (:e repeat) (:e s03-work-high-equations)
                                        (:e s03-clear-with-nonzero-observation))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
