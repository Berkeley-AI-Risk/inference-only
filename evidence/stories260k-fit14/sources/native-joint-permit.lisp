(in-package "SV")
(include-book "native-joint-effect-parked" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-released-original-clear-is-exactly-the-old-accepted-clear
   (implies (equal (car pins) 1)
     (iff (equal (acl2::m5ds-phase pins ref) :clear)
          (and (not (acl2::tp-get :tx ref))
               (s14-effect-m1-clear-p (s14-m1-received-frame ref)))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame s14-m1-received-frame
          s14-effect-m1-clear-p mv-nth (:e mv-nth) (:e equal)
          (:e car) (:e cdr) (:e zp) car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joint-released-command-observes-reset-and-the-original-clear-permit
  (let* ((rx (cadr pins))
         (pre (s14-public-native-pre prior 1 rx))
         (permit (if (equal (acl2::m5ds-phase pins ref) :clear) 0 1)))
    (implies (and (equal (car pins) 1)
                  (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref))
      (and (equal (svex-env-lookup "chip/service/n216_7" pre) permit)
           (equal (s14-control-sample :permit pre) permit)
           (equal (s14-control-sample :rst pre) 1))))
  :hints (("Goal"
    :use (s14-released-original-clear-is-exactly-the-old-accepted-clear
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance s14-effect-five-old-fields-determine-m1-packet-length-and-busy
            (s ref) (rx (cadr pins)))
          (:instance s14-effect-actual-released-contacts-follow-fitted-reply-classification
            (rx (cadr pins)))
          (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append
            (rst 1) (rx (cadr pins)))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
            (rst 1) (rx (cadr pins)))
          (:instance s14-effect-actual-before-after-environments (rst 1) (rx (cadr pins)))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
            (wire "chip/service/n216_7") (name :permit)
            (snapshot (s14-public-native-pre prior 1 (cadr pins))))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
            (wire "chip/service/service_rst_n") (name :rst)
            (snapshot (s14-public-native-pre prior 1 (cadr pins)))))
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
          s14-native-legal-control-statep (:e assoc-equal) (:e stringp)
          (:e s14-effect-m1-clear-p) (:e acl2::tp-kind) (:e acl2::tp-token)
          (:e car) (:e cdr) (:e equal) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
