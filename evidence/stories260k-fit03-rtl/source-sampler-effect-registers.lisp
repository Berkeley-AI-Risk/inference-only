(in-package "SV")
(include-book "source-sampler-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-sampler-register-observation-paths*
  (s03-sampler-source-paths *s03-sampler-storage-names*))

(local (defthmd s03-the-sampler-effect-probes-read-its-saved-registers-on-both-phases
  (and (s03-contact-saved-state-check-p *s03-sampler-register-observation-paths*)
       (s03-core-probe-miters-pass-p (s03-work-low-equations *s03-sampler-register-observation-paths*)
                                     *s03-source-sampler-state-expressions*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p) (:e s03-work-low-equations)
                                        (:e s03-core-probe-miters-pass-p))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-sampler-effect-observer-reads-the-exact-saved-registers-before-and-after-the-edge
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths *s03-sampler-register-observation-paths* pre)
                (s03-service-sampler-state prior))
         (equal (s03-measured-paths *s03-sampler-register-observation-paths* post)
                (s03-service-sampler-state next))))
  :hints (("Goal"
           :use (s03-the-sampler-effect-probes-read-its-saved-registers-on-both-phases
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-register-observation-paths*))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-low-equations *s03-sampler-register-observation-paths*))
                            (ys *s03-source-sampler-state-expressions*) (env prior))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-low-equations *s03-sampler-register-observation-paths*))
                            (ys *s03-source-sampler-state-expressions*)
                            (env (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-service-sampler-state) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
