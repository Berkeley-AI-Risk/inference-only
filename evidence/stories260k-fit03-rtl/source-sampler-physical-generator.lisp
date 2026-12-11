(in-package "SV")
(include-book "source-sampler-generator-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-physical-terminal"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-physical-seed-and-rng-probe-is-the-same-saved-sampler-projection
  (equal (s03-saved-seed-and-generator prior)
         (s03-local-sampler-generator (s03-service-sampler-state prior)))
  :hints (("Goal"
           :use ((:instance s03-four-generator-projections-commute-with-the-local-sampler-evaluation
                            (expressions *s03-source-sampler-state-expressions*) (env prior)))
           :in-theory (union-theories '(s03-saved-seed-and-generator s03-service-sampler-state
                                        (:e s03-work-low-equations) (:e s03-local-sampler-generator) (:e len) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-prepared-sampler-counts-3138-edges-to-retire-the-generator
  (implies (s03-local-sampling-entry-p scores saved)
    (and (s03-sampled-numeric-timing-cut-ready-p saved)
         (equal (s03-saved-local-sampler-clock-budget saved) 3138)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-entry-has-3138-clocks-left (bit-index (nth 17 saved))))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                        s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-saved-local-sampler-clock-budget (:e member-equal)
                                        (:e equal) (:e not) (:e nth) (:e zp) nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-prepared-released-source-sampler-advances-the-physical-generator-exactly-on-commit
  (b* ((saved (s03-service-sampler-state prior))
       (after (s03-service-state-after-pins pins prior common)))
    (implies (and (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-local-sampling-entry-p scores saved)
                  (s03-local-sampler-generator-defined-p saved)
                  (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
                  (<= (len pins) 3138))
      (equal (s03-saved-seed-and-generator after)
             (if (equal (len pins) 3138)
                 (append (list (nth 11 saved) (nth 12 saved))
                         (acl2::ts-advance (list (nth 13 saved) (nth 14 saved))))
               (s03-saved-seed-and-generator prior)))))
  :hints (("Goal"
           :use (s03-a-prepared-source-sampler-prefix-establishes-an-active-run-with-a-3138-clock-budget
                 (:instance s03-the-prepared-sampler-counts-3138-edges-to-retire-the-generator
                            (saved (s03-service-sampler-state prior)))
                 (:instance stories260k-fit03-the-isolated-active-sampler-preserves-its-generator-until-the-last-clock
                            (clocks (len pins)) (saved (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-the-physical-seed-and-rng-probe-is-the-same-saved-sampler-projection
                                        natp (:type-prescription len) (:e natp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
