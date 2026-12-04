; Carry arithmetic, storage, and observer invariants through the same pin sample.
(in-package "SV")

(include-book "native-joint-arithmetic-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-terminal-effect-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-joined-clock-invariant-provides-its-public-interfaces
   (implies (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
     (and (s14-joint-public-and-storage-alignment rom prior phase ref)
          (s14-joint-service-agrees rom prior phase ref)
          (acl2::m5ds-exclusive-reference-owner-p ref)
          (s14-native-non-exp-cursor-status-state-known prior)))
   :hints (("Goal"
     :use (s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask)
     :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
            s14-joint-public-and-storage-alignment)
          (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-arithmetic-numerical-clock-has-the-legal-pin-interface
   (implies (s14-service-numerical-clock-inputs pins rom prior ref)
     (and (equal pins (list (car pins) (cadr pins))) (bitp (cadr pins))))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '(s14-service-numerical-clock-inputs)
          (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-arithmetic-and-effect-providers-advance-one-literal-observer-clock
  (b* ((rst (car pins)) (rx (cadr pins))
       ((mv next pre post) (s14-native-observed-rise prior pins))
       ((mv & next-ghost) (s14-physical-record pre post edge ghost))
       (next-ref (acl2::m5ds-next pins edge rom ref))
       (next-phase (s14-routed-uart-phase-next prior phase rst rx))
       (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
       (next-defined (s14-scratch-service-defined-next bank pins rom ref defined))
       (next-slot (s14-fitted-slot-history-next pins prior ref slot))
       (next-fetch (s14-actual-two-fetch-path-next pins prior ghost edge ref fetch))
       (next-winner (s14-terminal-window-witness-next pins edge prior ref winner))
       (rank (s14-terminal-window-rank (m5d-vg-cursor-view prior)))
       (next-rank (s14-terminal-window-rank (m5d-vg-cursor-view next))))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe) (natp edge)
                  (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                  (s14-joined-arithmetic-state-p prior ref)
                  (s14-fitted-slot-history-p slot prior ref)
                  (s14-actual-two-fetch-path-p fetch prior ghost edge rom ref)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-terminal-window-witness-p rank winner rom prior ref)
                  (s14-joined-arithmetic-selected-data-p pins rom prior ref marks)
                  (s14-joined-selected-divider-intake-p pins rom prior ref past intake)
                  (s14-original-final-winner-issue-data-p pins rom prior ref)
                  (s14-aligned-v2-payloads-except-established-retirement-p pins prior ghost rom ref))
      (and (s14-effect-history-sample-ready pins prior ghost rom ref)
           (s14-service-numerical-clock-inputs pins rom prior ref)
           (s14-scratch-service-data-p pins rom prior ref)
           (s14-joined-service-invariant-p bank probe rom tape
             next next-phase next-ref next-marks next-defined)
           (s14-joined-arithmetic-state-p next next-ref)
           (s14-fitted-slot-history-p next-slot next next-ref)
           (s14-actual-two-fetch-path-p next-fetch next next-ghost (1+ edge) rom next-ref)
           (s14-observer-live-owner-agrees next-ghost next-ref)
           (s14-terminal-window-witness-p next-rank next-winner rom next next-ref))))
  :hints (("Goal"
    :use (s14-original-service-clock-preserves-the-joined-arithmetic-readiness-invariant
          s14-joined-clock-invariant-provides-its-public-interfaces
          s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
          s14-arithmetic-numerical-clock-has-the-legal-pin-interface
          s14-joined-fitted-clock-and-its-selected-payloads-supply-v2-readiness
          (:instance s14-terminal-window-restores-the-exact-v2-phase-payloads (witness winner))
          (:instance s14-joined-service-clock-extends-the-terminal-window-from-the-final-issued-operands
             (witness winner))
          (:instance s14-actual-service-clock-carries-the-two-fetch-reference-and-observer-endpoints
             (witness fetch))
          (:instance s14-literal-service-clock-extends-the-actual-fitted-slot-history (witness slot))
          s14-joint-ready-clock-provides-the-actual-observer-owner-contacts
          (:instance s14-observer-owner-agreement-is-preserved-by-live-and-new-physical-plan-clocks
             (pre (mv-nth 1 (s14-native-observed-rise prior pins)))
             (post (mv-nth 2 (s14-native-observed-rise prior pins))))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical (sample pins))
          (:instance s14-uart-projection-uses-only-the-two-sampled-input-pins (sample pins)))
    :in-theory (union-theories '(s14-observer-live-next-plan-contacts-match s14-public-native-pre
          mv-nth (:e mv-nth) (:e nfix) (:e equal) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
