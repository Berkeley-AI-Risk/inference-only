(in-package "SV")
(include-book "native-joint-effect-parked" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-joint-service-supplies-the-released-owner-and-engine-inputs
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-joint-service-sample-ready pins rom prior ref))
    (m5ds-released-owner-and-engine-inputs pins rom prior ref))
  :hints (("Goal"
    :use (s14-old-uart-and-physical-busy-and-length-determine-the-service-owner)
    :cases ((equal (car pins) 1))
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
                 m5ds-released-owner-and-engine-inputs member-equal (:e equal)
                 (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal 2"
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
                m5ds-released-owner-and-engine-inputs acl2::m5ds-phase member-equal
                (:e equal) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s14-routed-probe-reads-the-actual-released-snapshot-contact
  (implies (svex-lookup wire (cadr (s14-machine-tables)))
    (equal (m5d-kv-probe-bit wire prior rx)
           (svex-env-lookup wire (s14-public-native-pre prior 1 rx))))
  :hints (("Goal"
    :use ((:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (m5d-vg-contact wire)))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (rst 1)))
    :in-theory (union-theories '(m5d-kv-probe-bit m5d-kv-pre-pin m5d-vg-contact s14-public-pre-contact)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-joint-noncancelled-command-samples-the-literal-source-done
  (let* ((rx (cadr pins))
         (pre (s14-public-native-pre prior 1 rx))
         (done (if (m5ds-source-commit pins rom ref) 1 0)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (not (member-eq (acl2::m5ds-phase pins ref) '(:reset :clear))))
      (and (equal (svex-env-lookup "chip/service/done_Z" pre) done)
           (equal (s14-control-sample :done pre) done))))
  :hints (("Goal"
    :use (s14-joint-service-supplies-the-released-owner-and-engine-inputs
          m5ds-all-tape-ownership-ports-and-the-literal-source-command-follow-from-old-public-fields
          (:instance s14-routed-probe-reads-the-actual-released-snapshot-contact
             (wire "chip/service/done_Z") (rx (cadr pins)))
          (:instance s14-effect-actual-before-after-environments (rst 1) (rx (cadr pins)))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
             (wire "chip/service/done_Z") (name :done)
             (snapshot (s14-public-native-pre prior 1 (cadr pins)))))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
        m5ds-tape-phase-inputs (:e s14-machine-tables) (:e svex-lookup)
        (:e assoc-equal) (:e bitp) (:e stringp) (:e equal) member-equal
        (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
