(in-package "SV")
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (saved '(s03-service-sampler-state prior))
       (contacts `(s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 ,clock))))
    `(defthmd stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
       (implies (and (s03-sampled-numeric-timing-cut-ready-p ,saved)
                     (s03-source-isolated-sampler-controls-p ,contacts))
         (equal (s03-service-sampler-state (mv-nth 0 ,clock))
                (s03-live-sampler-edge ,saved)))
       :hints (("Goal"
                :use (s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                      (:instance s03-sampler-clock-with-inactive-write-enables-is-independent-of-the-payloads
                                 (saved ,saved) (rom acl2::*s03-packed-sampling-image*)
                                 (seed (nth 3 ,contacts)) (index (nth 5 ,contacts)) (score (nth 6 ,contacts))))
                :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-source-isolated-sampler-controls-p
                                             s03-typed-sampler-registers-p s03-live-sampler-edge)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
