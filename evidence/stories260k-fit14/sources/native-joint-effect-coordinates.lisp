(in-package "SV")
(include-book "native-joint-observer-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-tape-fetch-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)

(defthmd s14-joint-running-effect-cursor-and-transaction-are-the-original
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal (car pins) 1) (acl2::tp-get :plan ref) (not (acl2::tp-get :tx ref))
           (s14-progress-domain view)
           (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
           (equal (acl2::tp-get :age ref) age)
           (equal (acl2::m5d-inflight rom ref)
                  (acl2::m5d-cursor-transaction pc i j k ell pos
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance m5d-running-hardware-has-the-source-coordinate
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance acl2::m5ds-the-live-pipeline-transaction-is-the-original-decoded-cursor-operation
             (acl2::rom rom) (acl2::ref ref)
             (acl2::pc (nth 2 (m5d-vg-cursor-view prior))) (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
             (acl2::i (nth 4 (m5d-vg-cursor-view prior))) (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
             (acl2::k (nth 6 (m5d-vg-cursor-view prior))) (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
             (acl2::pos (nth 8 (m5d-vg-cursor-view prior))) (acl2::limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
          m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
          car-cons cdr-cons (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-original-run-has-no-accepted-clear
  (implies (equal (acl2::m5ds-phase pins ref) :run)
    (not (s14-effect-m1-clear-p (s14-m1-received-frame ref))))
  :hints (("Goal"
    :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame s14-m1-received-frame
          s14-effect-m1-clear-p mv-nth (:e mv-nth) (:e equal) (:e car) (:e cdr)
          (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-joint-running-clock-supplies-original-effect-owner-and-permit
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-joint-service-sample-ready pins rom prior ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (and (bitp (cadr pins))
         (s14-native-legal-control-statep prior)
         (s14-effect-old-service-fields-agree prior ref)
         (acl2::tp-get :plan ref)
         (not (acl2::tp-get :tx ref))
         (not (s14-effect-m1-clear-p (s14-m1-received-frame ref)))
         (equal (s14-control-sample :rst (s14-public-native-pre prior 1 (cadr pins))) 1)
         (equal (s14-control-sample :permit (s14-public-native-pre prior 1 (cadr pins))) 1)))
  :hints (("Goal"
    :use (s14-original-run-has-no-accepted-clear
          s14-joint-released-command-observes-reset-and-the-original-clear-permit
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
          (:e equal) (:e car) (:e cdr) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
