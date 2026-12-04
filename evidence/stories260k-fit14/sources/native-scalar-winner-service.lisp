; Supply the public winner mask at the same clock as the original service.
(in-package "SV")

(include-book "native-scalar-winner-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :dir :fit14-joint :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-parked-numerical" :dir :fit14-joint :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-parked-winner" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-winner-service-result-cut-p (pins rom prior ref)
  (let ((pre (s14-public-native-pre prior 1 (cadr pins))))
    (implies (equal (svex-env-lookup *s14-winner-clock-enable-name* pre) 1)
      (equal (s14-native-store-result-projection 64 pre)
             (loghead 64 (nth 3 (s14-scratch-original-txn rom ref)))))))

(local
 (defthmd s14-winner-frame-legal-controller-includes-the-old-mask
   (implies (s14-native-legal-control-statep prior)
     (s14-native-winner-bits-known prior))
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-legal-control-statep
                  s14-native-previous-controls-known s14-native-winner-bits-known
                  svex-env-check-boolmasks (:e svar-p) (:e s14-public-register-key)
                  (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-winner-frame-original-running-cursor-satisfies-the-physical-command-domain
   (let* ((view (m5d-vg-cursor-view prior)) (age (nth 3 view)) (pc (nth 2 view)))
     (implies (and (bitp (cadr pins))
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run))
       (and (natp pc) (< pc 104) (integerp age) (equal (car view) 1) (equal (cadr view) 0)
            (equal (svex-env-lookup "chip/service/n216_7"
                                    (s14-public-native-pre prior 1 (cadr pins))) 1))))
   :hints (("Goal"
     :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
           s14-aligned-original-running-clock-has-released-physical-permit)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-progress-domain
                  unsigned-byte-p integer-range-p natp nth
                  (:e nth) (:e <) (:e zp) (:e bitp) (:e equal) car-cons cdr-cons)
                (theory 'minimal-theory))
     :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t))))

(defthmd s14-aligned-running-service-clock-derives-the-joined-winner-mask
  (let* ((rx (cadr pins)) (pre (s14-public-native-pre prior 1 rx))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-winner-service-result-cut-p pins rom prior ref))
      (and (s14-native-winner-bits-known next)
           (implies (equal (svex-env-lookup *s14-winner-clock-enable-name* pre) 1)
             (equal (svex-env-lookup (s14-public-register-key "winner") next)
                    (loghead 9 (nth 3 (s14-scratch-original-txn rom ref))))))))
  :hints (("Goal"
    :use (s14-winner-frame-original-running-cursor-satisfies-the-physical-command-domain
          s14-winner-frame-legal-controller-includes-the-old-mask
          (:instance s14-released-running-winner-ce-selects-only-the-two-original-age-seven-slots
                     (rx (cadr pins)))
          (:instance s14-event-routed-one-pre (rst 1) (rx (cadr pins)))
          (:instance s14-fitted-winner-clock-carries-the-old-mask-or-the-selected-original-result
            (rx (cadr pins)) (rst 1) (result (nth 3 (s14-scratch-original-txn rom ref)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
                  s14-winner-service-result-cut-p (:e bitp) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-parked-service-clock-preserves-the-old-winner-mask
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (bitp rst) (bitp rx)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (equal (acl2::m5ds-phase pins ref) :run)))
      (s14-native-winner-bits-known (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use (s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
          s14-winner-frame-legal-controller-includes-the-old-mask
          (:instance s14-fitted-winner-ce-is-quiet-on-a-parked-cursor-clock
                     (rst (car pins)) (rx (cadr pins)))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
                     (rst (car pins)) (rx (cadr pins)) (wire *s14-winner-clock-enable-name*))
          (:instance s14-event-routed-one-pre (rst (car pins)) (rx (cadr pins)))
          (:instance s14-real-winner-disabled-ce-preserves-the-control-mask-without-any-public-state-premise
                     (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-native-winner-bits-known
                  (:e svex-lookup) (:e s14-machine-tables) (:e car) (:e cdr)
                  (:e equal) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-literal-cold-reset-establishes-the-public-winner-mask
  (s14-native-winner-bits-known (s14-public-native-high (s14-native-cold powerup) 0 1))
  :hints (("Goal"
    :use ((:instance s14-native-legal-control-state-holds-after-the-compulsory-reset (rx 1))
          (:instance s14-winner-frame-legal-controller-includes-the-old-mask
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high
          s14-native-observed-rise mv-nth (:e mv-nth) (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-each-aligned-service-clock-preserves-the-actual-public-winner-mask
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (bitp rst) (bitp rx)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (implies (equal (acl2::m5ds-phase pins ref) :run)
                    (s14-winner-service-result-cut-p pins rom prior ref)))
      (s14-native-winner-bits-known (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run))
    :use (s14-aligned-running-service-clock-derives-the-joined-winner-mask
          s14-aligned-parked-service-clock-preserves-the-old-winner-mask
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
