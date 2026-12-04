(in-package "SV")

(include-book "native-joint-core-fault" :dir :fit14-public-core
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-running-numerical" :dir :fit14-public-core
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-observer-owner" :dir :fit14-public-core
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-public-prefix-control-p (rom prior phase ref)
  (and (s14-joint-public-and-storage-alignment rom prior phase ref)
       (acl2::m5ds-exclusive-reference-owner-p ref)
       (equal (s14-core-delayed-fault prior) 0)))

(defund s14-public-service-pins-p (pins)
  (and (equal pins (list (car pins) (cadr pins)))
       (bitp (car pins)) (bitp (cadr pins))))

; These are the selected running contacts. The terminal provider is separate
; because only a committing reference edge uses the sampled winner's value.
(defund s14-public-running-contacts-p (pins rom prior ref)
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior)))
    (implies (equal (acl2::m5ds-phase pins ref) :run)
      (and (m5d-rkv-healthy-clock prior rx)
           (s14-native-winner-bits-known (s14-public-native-high prior 1 rx))
           (implies (m5d-rkv-store-event (nth 2 view) (nth 3 view))
             (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                    (loghead 64 (nth 3 (acl2::m5d-inflight rom ref)))))))))

(defund s14-public-committing-winner-p (pins rom prior ref)
  (let ((commit (m5ds-source-commit pins rom ref)))
    (implies commit
      (equal (m5d-tap-original-winner 9 prior (cadr pins)) (cadr commit)))))

(defthmd s14-public-prefix-derives-physical-old-busy-length-and-launch-cache
  (implies (s14-public-prefix-control-p rom prior phase ref)
    (and (s14-native-legal-control-statep prior)
         (s14-fitted-old-busy-and-length-match prior ref)
         (m5ds-old-public-cache-agreement prior ref)
         (equal (nth 1 (m5d-vg-cursor-view prior)) 0)))
  :hints (("Goal" :use s14-fitted-delayed-fault-is-cursor-field-one
           :in-theory (union-theories '(s14-public-prefix-control-p s14-joint-public-and-storage-alignment
                 s14-logical-tape-counts-agree m5ds-old-public-cache-agreement s14-fitted-public-mode
                 nth (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-prefix-compulsory-reset-establishes-control
  (s14-public-prefix-control-p rom (s14-public-native-high (s14-native-cold powerup) 0 1)
                               nil (acl2::tp-reset))
  :hints (("Goal" :use (s14-compulsory-reset-establishes-joint-public-and-storage-alignment
                 s14-compulsory-reset-clears-the-core-fault-from-arbitrary-powerup
                 acl2::m5ds-reset-establishes-exclusive-reference-service-ownership)
           :in-theory (union-theories '(s14-public-prefix-control-p) (theory 'minimal-theory)))))

(local
 (defthmd s14-public-running-original-clock-is-released
   (implies (equal (acl2::m5ds-phase pins ref) :run)
            (equal (car pins) 1))
   :hints (("Goal" :use ((:instance acl2::m5ds-phase-run-has-old-busy
                            (acl2::pins pins) (acl2::s ref)))
            :in-theory (theory 'minimal-theory)))))

(defthmd s14-public-prefix-running-contacts-supply-running-numerical-inputs
  (implies (and (s14-public-prefix-control-p rom prior phase ref)
                (s14-public-service-pins-p pins)
                (equal (acl2::m5ds-phase pins ref) :run)
                (s14-public-running-contacts-p pins rom prior ref)
                (s14-public-committing-winner-p pins rom prior ref))
    (s14-service-numerical-clock-inputs pins rom prior ref))
  :hints (("Goal"
           :use (s14-public-running-original-clock-is-released
                 s14-aligned-running-clock-derives-numerical-readiness-from-healthy-controls-winner-and-cache-result)
           :in-theory (union-theories '(s14-public-prefix-control-p s14-public-service-pins-p
                 s14-public-running-contacts-p s14-public-committing-winner-p m5ds-terminal-winner-input)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-prefix-clock-derives-sample-readiness-and-keeps-zero-fault
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (s14-public-prefix-control-p rom prior phase ref)
                  (s14-public-service-pins-p pins)
                  (implies (and (equal rst 1) (not (equal (acl2::m5ds-phase pins ref) :run)))
                    (s14-native-non-exp-cursor-status-state-known prior))
                  (s14-public-running-contacts-p pins rom prior ref)
                  (s14-public-committing-winner-p pins rom prior ref))
      (and (s14-service-numerical-clock-inputs pins rom prior ref)
           (s14-joint-service-sample-ready pins rom prior ref)
           (equal (s14-core-delayed-fault (s14-public-native-high prior rst rx)) 0))))
  :hints (("Goal"
           :cases ((equal (car pins) 1) (equal (acl2::m5ds-phase pins ref) :run))
           :use (s14-public-prefix-running-contacts-supply-running-numerical-inputs
                 s14-one-qualified-service-clock-preserves-zero-core-fault
                 s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs)
           :in-theory (union-theories '(s14-public-prefix-control-p s14-public-service-pins-p
                 s14-core-fault-clock-inputs (:e equal))
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-prefix-clock-advances-control-and-samples-the-original-uart
  (b* ((rst (car pins)) (rx (cadr pins))
       (next (s14-public-native-high prior rst rx))
       (next-phase (s14-routed-uart-phase-next prior phase rst rx))
       (next-ref (acl2::m5ds-next pins edge rom ref))
       ((mv & pre post) (s14-native-observed-rise prior pins)))
    (implies (and (s14-public-prefix-control-p rom prior phase ref)
                  (s14-public-service-pins-p pins)
                  (implies (and (equal rst 1) (not (equal (acl2::m5ds-phase pins ref) :run)))
                    (s14-native-non-exp-cursor-status-state-known prior))
                  (s14-public-running-contacts-p pins rom prior ref)
                  (s14-public-committing-winner-p pins rom prior ref))
      (and (s14-joint-service-sample-ready pins rom prior ref)
           (s14-public-prefix-control-p rom next next-phase next-ref)
           (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
                  (acl2::tp-tx-pin (acl2::tp-get :tx next-ref)))
           (s14-observer-live-next-plan-contacts-match pins edge rom pre post ref))))
  :hints (("Goal"
           :use (s14-public-prefix-clock-derives-sample-readiness-and-keeps-zero-fault
                 s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
                 s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
                 s14-joint-ready-clock-provides-the-actual-observer-owner-contacts
                 (:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref)))
           :in-theory (union-theories '(s14-public-prefix-control-p s14-joint-public-and-storage-alignment
                                                        s14-joint-service-agrees acl2::m5ds-next)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
