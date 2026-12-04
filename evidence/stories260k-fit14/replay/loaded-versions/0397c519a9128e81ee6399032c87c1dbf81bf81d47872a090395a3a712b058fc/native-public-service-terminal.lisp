(in-package "SV")

(include-book "native-public-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-window-history" :dir :fit14-public-core
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-public-terminal-issue-contact-p (pins rom prior ref)
  (let ((rank (s14-terminal-window-rank (m5d-vg-cursor-view prior)))
        (next (s14-public-native-high prior (car pins) (cadr pins))))
    (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                  (equal rank 0)
                  (posp (s14-terminal-window-rank (m5d-vg-cursor-view next))))
      (s14-final-winner-issue-operands-match prior pins rom ref))))

(local
 (defthmd s14-public-committing-clock-selects-the-fitted-terminal-contact
   (implies (and (bitp (cadr pins)) (equal pins (list (car pins) (cadr pins)))
                 (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (s14-native-non-exp-cursor-status-state-known prior)
                 (m5ds-source-commit pins rom ref))
     (s14-aligned-terminal-service-clockp rom prior phase ref (cadr pins)))
   :hints (("Goal"
            :use (s14-aligned-nonterminal-running-clock-has-the-physical-store-controls
                  s14-aligned-original-running-clock-has-released-physical-permit
                  (:instance m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain
                    (rx (cadr pins)))
                  m5ds-the-original-done-wire-asserts-exactly-when-the-m1-service-commits
                  (:instance s14-routed-probe-reads-the-actual-released-snapshot-contact
                    (wire "chip/service/done_Z") (rx (cadr pins)))
                  (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
            :in-theory (union-theories '(s14-aligned-terminal-service-clockp
                 s14-joint-public-and-storage-alignment s14-joint-service-agrees m5ds-cursor-cache-and-tape
                 m5d-vg-uncancelled s14-public-native-pre s14-native-observed-rise
                 s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
                 m5ds-source-commit (:e s14-machine-tables) (:e svex-lookup)
                 (:e equal) (:e bitp) (:e car) (:e cdr) car-cons cdr-cons)
               (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-public-prefix-committing-winner-comes-from-the-reached-window
  (implies (and (s14-public-service-pins-p pins)
                (s14-public-prefix-control-p rom prior phase ref)
                (implies (equal (car pins) 1) (s14-native-non-exp-cursor-status-state-known prior))
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref))
    (s14-public-committing-winner-p pins rom prior ref))
  :hints (("Goal"
           :use (s14-public-committing-clock-selects-the-fitted-terminal-contact
                 (:instance s14-reached-window-discharges-the-joined-and-literal-terminal-winner-input
                   (rx (cadr pins)))
                 (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
           :in-theory (union-theories '(s14-public-service-pins-p s14-public-prefix-control-p
                 s14-public-committing-winner-p m5ds-terminal-winner-input m5ds-source-commit
                 (:e equal) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-public-prefix-supplies-the-window-rising-clock-inputs
   (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
          (next-phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
          (next-ref (acl2::m5ds-next pins edge rom ref)))
     (implies (and (s14-public-service-pins-p pins)
                   (s14-public-prefix-control-p rom prior phase ref)
                   (s14-public-prefix-control-p rom next next-phase next-ref)
                   (s14-public-running-contacts-p pins rom prior ref)
                   (s14-public-terminal-issue-contact-p pins rom prior ref))
       (s14-terminal-history-clock-inputs-p pins edge rom prior phase ref)))
   :hints (("Goal"
            :use ((:instance s14-public-prefix-derives-physical-old-busy-length-and-launch-cache
                     (prior (s14-public-native-high prior (car pins) (cadr pins)))
                     (phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
                     (ref (acl2::m5ds-next pins edge rom ref))))
            :in-theory (union-theories '(s14-public-service-pins-p s14-public-prefix-control-p
                 s14-public-terminal-issue-contact-p s14-public-running-contacts-p
                 s14-terminal-history-clock-inputs-p m5d-rkv-healthy-clock)
               (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-public-prefix-clock-extends-the-terminal-window
  (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (next-witness (s14-terminal-window-witness-next pins edge prior ref witness)))
    (implies (and (s14-public-service-pins-p pins)
                  (s14-public-prefix-control-p rom prior phase ref)
                  (s14-public-prefix-control-p rom next next-phase next-ref)
                  (s14-public-running-contacts-p pins rom prior ref)
                  (s14-public-terminal-issue-contact-p pins rom prior ref)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref))
      (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view next))
        next-witness rom next next-ref)))
  :hints (("Goal" :use (s14-public-prefix-supplies-the-window-rising-clock-inputs
                 s14-one-service-clock-extends-the-reached-terminal-window)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-prefix-compulsory-reset-empties-the-terminal-window
  (let ((next (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view next))
                                  nil rom next (acl2::tp-reset)))
  :hints (("Goal"
           :use ((:instance s14-physical-reset-clears-the-terminal-window-rank
                    (prior (s14-native-cold powerup)) (rx 1)))
           :in-theory (union-theories '(s14-terminal-window-witness-p (:e bitp) (:e posp))
                (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
