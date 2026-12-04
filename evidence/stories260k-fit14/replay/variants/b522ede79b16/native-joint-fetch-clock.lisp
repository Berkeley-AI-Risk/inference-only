; The FETCH providers may use the service's clock readiness to read storage.
; Derive that readiness from control and held state before using their data.
(in-package "SV")

(include-book "native-joint-running-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-terminal-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-winner-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-joined-fetch-keeps-the-actual-winner-mask
   (b* ((pins (list 1 rx))
        (age (nfix (acl2::tp-get :age ref))))
     (implies (and (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (or (equal age 0) (equal age 1)))
       (s14-native-winner-bits-known (s14-public-native-high prior 1 rx))))
   :hints (("Goal"
     :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (pins (list 1 rx)))
           (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (pins (list 1 rx)))
           (:instance s14-aligned-original-running-clock-has-released-physical-permit
             (pins (list 1 rx)))
           (:instance s14-aligned-running-service-clock-derives-the-joined-winner-mask
             (pins (list 1 rx)))
           s14-released-running-winner-ce-selects-only-the-two-original-age-seven-slots)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-progress-domain
           s14-winner-service-result-cut-p (:e bitp) (:e equal) (:e integerp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-live-fetch-clock-is-ready-before-reading-the-selected-data
  (b* ((pins (list 1 rx)) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-native-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref))
      (and (s14-joint-service-sample-ready pins rom prior ref)
           (m5d-rkv-healthy-clock prior rx)
           (m5d-vg-healthy-contacts prior rx)
           (m5d-vg-uncancelled prior rx)
           (s14-native-winner-bits-known (s14-public-native-high prior 1 rx)))))
  :hints (("Goal"
    :use (s14-joined-fetch-keeps-the-actual-winner-mask
          s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (pins (list 1 rx)))
          (:instance s14-aligned-ordinary-running-age-is-healthy-from-the-actual-binary-status
            (pins (list 1 rx)))
          (:instance s14-current-window-witness-provides-original-winner-on-the-committing-clock
            (pins (list 1 rx)))
          (:instance s14-aligned-running-clock-derives-numerical-readiness-from-healthy-controls-winner-and-cache-result
            (pins (list 1 rx)))
          (:instance s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
            (pins (list 1 rx))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-rkv-store-event m5d-rkv-healthy-clock
          (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
