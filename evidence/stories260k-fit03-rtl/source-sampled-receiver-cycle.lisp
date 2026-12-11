(in-package "SV")
(include-book "source-receiver-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next & &) (s03-work-edge env))
       (receiver (s03-receiver-state prior))
       (after (s03-receiver-state next))
       ((mv reference-next & &) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1) (bitp (cadr pins))
                  (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled)))
      (and (s14-rxp after)
           (equal (s14-rx-decode after) (acl2::tp-get :rx reference-next)))))
  :hints (("Goal"
           :use (stories260k-fit03-released-source-clock-steps-the-saved-uart-receiver
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s14-rx-step-correspondence
                            (s (s03-receiver-state prior)) (pin (cadr pins)) (reset 1))
                 (:instance acl2::s03-every-released-reference-cycle-advances-the-receiver-from-the-binary-input-clock
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
           :in-theory (union-theories '(s03-configured-source-edge (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
