; Discharge the one-clock obligations for every legal binary pin sample.
(in-package "SV")

(include-book "native-joint-v2-current-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-complete-issue-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-retirement-providers" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-legal-pin-proves-the-clock-providers
  (implies (and (s14-v2-complete-prefix-p powerup prefix)
                (equal pins (list (car pins) (cadr pins)))
                (bitp (car pins)) (bitp (cadr pins)))
    (s14-v2-clock-providers-p powerup pins prefix))
  :hints (("Goal"
    :use (s14-v2-current-provider-join-requires-only-the-reached-issue-and-retirement-cases
          (:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-v2-the-actual-age-two-pin-proves-the-issue-clock-providers
             (probe 0) (tape nil) (rx (cadr pins)))
          (:instance s14-v2-the-actual-retirement-pin-proves-the-clock-providers
             (probe 0) (tape nil) (rx (cadr pins))))
    :in-theory (union-theories '(s14-v2-complete-prefix-p (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
