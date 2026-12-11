(in-package "SV")
(include-book "source-sampler-effect-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-phase-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-each-measured-path-is-the-corresponding-vector-entry
  (implies (and (natp index) (< index (len paths)))
    (equal (s260-pin (nth index paths) observation)
           (nth index (s03-measured-paths paths observation))))
  :hints (("Goal" :induct (nth index paths)
           :in-theory (enable s260-pin s03-measured-paths))))

(defthmd s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
  (implies (and (equal (s03-measured-paths *s03-sampler-register-observation-paths* observation) saved)
                (natp index) (< index (len *s03-sampler-register-observation-paths*))
                (equal (nth index *s03-sampler-register-observation-paths*) (cons "sampler" name)))
    (equal (s03-sampler-effect-word name width signedp observation)
           (s260-pin-word (nth index saved) width signedp)))
  :hints (("Goal"
           :use ((:instance s03-each-measured-path-is-the-corresponding-vector-entry
                            (paths *s03-sampler-register-observation-paths*)))
           :in-theory (union-theories '(s03-sampler-effect-word)
                                      (theory 'minimal-theory)))))

(defthmd s03-released-sampler-input-vector-gives-the-observed-control-pins
  (implies (equal (s03-measured-paths *s03-sampler-service-paths* pre)
                  (list 1 0 0 seed 0 index score))
    (and (equal (s260-pin "rst_n" pre) 1)
         (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin "score_write" pre) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin cons-equal)
                           (svex-env-lookup)))))

(local (defthmd s03-single-sampler-history-edge-is-the-configured-local-update
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common)))
    (equal (s03-service-sampler-state next)
           (s03-sampler-local-clock (s03-service-sampler-state prior)
             (s03-measured-paths *s03-sampler-service-paths* pre) acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                            (pins (list pins))))
           :in-theory (union-theories '(s03-sampler-contact-history s03-sampler-saved-state-history
                                        s03-sampler-local-state-history cons-equal car-cons cdr-cons (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (before (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (inputs (s03-measured-paths *s03-sampler-service-paths* pre)))
    (and (equal (s03-measured-paths *s03-sampler-register-observation-paths* pre) before)
         (equal (s03-measured-paths *s03-sampler-register-observation-paths* post) after)
         (equal after (s03-sampler-local-clock before inputs acl2::*s03-packed-sampling-image*))))
  :hints (("Goal"
           :use (stories260k-fit03-the-sampler-effect-observer-reads-the-exact-saved-registers-before-and-after-the-edge
                 s03-single-sampler-history-edge-is-the-configured-local-update
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-service-paths*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
