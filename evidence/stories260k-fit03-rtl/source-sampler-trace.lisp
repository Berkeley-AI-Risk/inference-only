(in-package "SV")
(include-book "source-sampler-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-sampler-contact-history (pins prior common)
  (if (endp pins) nil
    (b* (((mv next pre &) (s03-configured-source-edge prior (car pins) common)))
      (cons (s03-measured-paths *s03-sampler-service-paths* pre)
            (s03-sampler-contact-history (cdr pins) next common)))))

(defun s03-sampler-saved-state-history (pins prior common)
  (if (endp pins) nil
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (cons (s03-service-sampler-state next)
            (s03-sampler-saved-state-history (cdr pins) next common)))))

(defun s03-sampler-local-state-history (inputs saved)
  (if (endp inputs) nil
    (let ((next (s03-sampler-local-clock saved (car inputs) acl2::*s03-packed-sampling-image*)))
      (cons next (s03-sampler-local-state-history (cdr inputs) next)))))

(local (defthmd s03-sampler-saved-state-only-reads-delay-keys
  (equal (s03-service-sampler-state (s03-source-edge-environment prior pins common))
         (s03-service-sampler-state prior))
  :hints (("Goal"
           :use ((:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-source-sampler-state-expressions*)))
           :in-theory (union-theories '(s03-service-sampler-state (:e svexlist-vars) (:e subsetp-equal)
                                        (:e intersectp-equal) (:e svarlist-fix) (:e svex-alist-keys) (:e cons))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-configured-transition-enacts-the-bound-sampler-clock
  (let ((edge (s03-configured-source-edge prior pins common)))
    (equal (s03-service-sampler-state (mv-nth 0 edge))
           (s03-sampler-local-clock (s03-service-sampler-state prior)
                    (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 edge))
                    acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use (s03-sampler-saved-state-only-reads-delay-keys
                 s03-configured-edge-reads-the-authenticated-sampler-rom
                 (:instance stories260k-fit03-service-sampler-clock-uses-observed-inputs-and-saved-data
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(defthm stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
  (equal (s03-sampler-saved-state-history pins prior common)
         (s03-sampler-local-state-history (s03-sampler-contact-history pins prior common)
                                           (s03-service-sampler-state prior)))
  :hints (("Goal" :induct (s03-sampler-saved-state-history pins prior common)
           :in-theory (union-theories '(s03-sampler-saved-state-history s03-sampler-contact-history
                                        s03-sampler-local-state-history s03-configured-transition-enacts-the-bound-sampler-clock
                                        car-cons cdr-cons endp atom (:e consp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
