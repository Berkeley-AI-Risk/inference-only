; Admit the approved fitted-chip statement after discharging every legal pin history.
(in-package "ACL2")

(include-book "native-joint-v2-all-pin-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
 (value (append *tp-v2-top-event*
                '(:hints (("Goal"
                           :use ((:instance sv::s14-v2-every-legal-history-has-the-approved-records-from-physical-reset
                                      (sv::history history) (sv::powerup powerup)))
                           :in-theory (theory 'minimal-theory)
                           :do-not '(preprocess) :do-not-induct t))))))
