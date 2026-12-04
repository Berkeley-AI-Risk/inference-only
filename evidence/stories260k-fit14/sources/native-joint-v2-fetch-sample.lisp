; Discharge the common FETCH data obligations at the reached physical sample.
(in-package "SV")

(include-book "native-joint-v2-prefix-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reached-fetch-sample" :dir :fit14-joint :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-prefix-selected-fetch-supplies-the-common-clock-observations
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & past) prefix)
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* past powerup rx))
      (and (s14-checked-fetch-sample-p prior rx ref)
           (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))
           (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref)
           (s14-joint-service-sample-ready (list 1 rx) rom prior ref))))
  :hints (("Goal"
    :use ((:instance s14-a-reached-fetch-supplies-its-exact-ready-sample-for-the-later-issue
             (history (caddr (cddddr (cddddr prefix))))
             (winner (cadr (cddddr (cddddr prefix))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-storage-origin-p
          s14-v2-prefix-tested-scratch-clocks-p s14-joined-service-invariant-p
          s14-checked-fetch-sample-p (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
