(in-package "SV")
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-state-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-command-history-composes-at-the-measured-uart-successor
  (b* (((list next at reference-next cursor-next)
        (s03-run-active-sampler-command-history prefix source edge rom reference cursor)))
    (equal (s03-run-active-sampler-command-history (append prefix suffix) source edge rom reference cursor)
           (s03-run-active-sampler-command-history suffix next at rom reference-next cursor-next)))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history prefix source edge rom reference cursor)
           :in-theory (union-theories '(s03-run-active-sampler-command-history
                                        binary-append endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-command-history-runs-the-actual-source-and-reference-projections
  (b* (((list next edge-next reference-next &)
        (s03-run-active-sampler-command-history pins source edge rom reference cursor)))
    (and (equal next (s03-service-state-after-pins pins source (s260-source-configuration)))
         (equal reference-next (acl2::s03-sampled-reference-after-pins pins edge rom reference))
         (implies (natp edge) (equal edge-next (+ edge (len pins))))))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history pins source edge rom reference cursor)
           :in-theory (e/d (s03-run-active-sampler-command-history s03-service-state-after-pins
                            acl2::s03-sampled-reference-after-pins len natp nfix)
                           (s03-configured-source-edge s03-trained-work-edge acl2::ts-cycle))))))

(defthmd s03-the-observer-and-command-histories-end-at-the-same-physical-clock-boundary
  (b* (((list source-next edge-next & reference-next)
        (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference))
       ((list after at sampled &)
        (s03-run-active-sampler-command-history pins source edge rom reference cursor)))
    (implies (natp edge)
      (and (equal after source-next) (equal at edge-next) (equal sampled reference-next))))
  :hints (("Goal"
           :use (s03-the-command-history-runs-the-actual-source-and-reference-projections
                 (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                            (prior source)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
