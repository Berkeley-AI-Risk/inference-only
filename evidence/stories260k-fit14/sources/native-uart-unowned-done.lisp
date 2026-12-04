(in-package "SV")
(include-book "reference-service-owner-exclusive" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "native-uart-physical-completion" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-unowned-released-service-clock-has-neither-physical-nor-original-completion
  (let ((metadata (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (not (acl2::tp-get :plan s))
                  (equal (car (s14-fitted-public-mode prior)) 0))
      (and (equal (svex-env-lookup "done" metadata) 0)
           (not (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s))))))
  :hints (("Goal"
    :use ((:instance s14-done-never-overrides-clear-and-never-occurs-without-an-owner (rst 1))
          (:instance s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer (rst 1))
          (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
          (:instance acl2::m5ds-reference-clock-without-a-plan-cannot-commit
            (acl2::pins (list 1 rx)) (acl2::edge edge) (acl2::rom rom) (acl2::s s)))
    :in-theory (union-theories '(s14-native-legal-control-statep s14-uart-qualified-completion
                    s14-reply-classification-inputs-p bitp (:e bitp) (:e equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-original-transmission-has-no-completion-on-either-machine
  (let ((metadata (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (acl2::m5ds-exclusive-reference-owner-p s)
                  (acl2::tp-get :tx s)
                  (equal (car (s14-fitted-public-mode prior))
                         (if (acl2::tp-get :plan s) 1 0)))
      (and (equal (svex-env-lookup "done" metadata) 0)
           (not (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s))))))
  :hints (("Goal"
    :use (s14-unowned-released-service-clock-has-neither-physical-nor-original-completion
          (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s s)))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
