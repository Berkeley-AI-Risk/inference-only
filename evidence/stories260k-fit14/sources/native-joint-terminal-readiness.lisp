; Use the reached publication window to supply the current terminal winner.
(in-package "SV")

(include-book "native-joint-fault-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-window-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-original-commit-has-the-fitted-terminal-clock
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
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-current-window-witness-provides-original-winner-on-the-committing-clock
  (implies (and (bitp (cadr pins)) (equal pins (list (car pins) (cadr pins)))
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-native-non-exp-cursor-status-state-known prior)
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref))
    (m5ds-terminal-winner-input pins rom prior ref))
  :hints (("Goal"
    :use (s14-aligned-original-commit-has-the-fitted-terminal-clock
          (:instance s14-reached-window-discharges-the-joined-and-literal-terminal-winner-input
            (rx (cadr pins)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(m5ds-terminal-winner-input m5ds-source-commit
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
   (implies (s14-native-cursor-status-state-known prior)
     (s14-native-non-exp-cursor-status-state-known prior))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env prior) (boolmasks *s14-cursor-additional-status-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (needed *s14-non-exp-cursor-additional-status-masks*)
                      (supplied *s14-cursor-additional-status-masks*) (env prior)))
     :in-theory (union-theories '(s14-native-cursor-status-state-known
          s14-native-non-exp-cursor-status-state-known
          (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defund s14-joined-clock-data-without-terminal-winner-p (pins rom prior ref)
  (let* ((rst (car pins)) (rx (cadr pins))
         (base (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx))
         (phase (acl2::m5ds-phase pins ref))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (txn (s14-scratch-original-txn rom ref))
         (dst (nth 2 txn))
         (terminal (s14-event-cursor-can-complete view)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
         (implies (not (equal phase :launch))
           (implies (equal (svex-eval (s14-exp-native-next-request) base) 1)
             (integerp (s14-scalar-actual-word :a t prior))))
         (implies (equal phase :run)
           (and (implies (or (equal age 2) (equal age 127))
                  (m5d-vg-healthy-contacts prior rx))
                (s14-native-winner-bits-known next)
                (implies (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age base))
                (implies (or (m5d-rkv-store-event pc age)
                             (and (not terminal) (s14-scratch-original-write-clock rom ref)
                                  (assoc-eq (car dst) acl2::*s14-scratch-layout*)))
                  (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                         (loghead 64 (nth 3 txn)))))))))

(defthmd s14-joined-clock-with-terminal-witness-supplies-the-established-data-obligations
  (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref)
                (s14-joined-clock-data-without-terminal-winner-p pins rom prior ref))
    (s14-joined-clock-requires-data-except-the-established-launch-fault pins rom prior ref))
  :hints (("Goal"
    :use (s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
          s14-current-window-witness-provides-original-winner-on-the-committing-clock)
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joined-clock-data-without-terminal-winner-p
          s14-joined-clock-requires-data-except-the-established-launch-fault
          s14-joined-service-clock-obligations-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
