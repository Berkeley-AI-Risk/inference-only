(in-package "SV")
(include-book "native-public-parser" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(defun s14-public-control-masks (fields)
 (if (endp fields) nil
  (acons (s14-public-register-key (cadar fields))
    (if (equal (cadddr (car fields)) :status) 203 (1- (ash 1 (caddar fields))))
    (s14-public-control-masks (cdr fields)))))
(defconst *s14-fitted-validator-inputs*
 (cons '("service_rst_n" . 1)
   (s14-public-control-masks
    (append *s14-public-parser-state* *s14-public-mode-state* *s14-public-serializer-state*
            *s14-public-tx-state* '(("rx_valid" "rx_valid" 1) ("rx_byte" "rx_byte" 8))))))
(defconst *s14-fitted-completion-inputs*
 (append *s14-fitted-validator-inputs*
 (s14-public-control-masks
  '(("fault" ("core" . "fault") 1) ("pc" ("core" . "pc") 8)
    ("age" ("core" . "age") 7) ("ii" ("core" . "weight_ii") 9)
    ("jj" ("core" . "weight_jj") 8) ("kk" ("core" . "kk") 3)
    ("ell" ("core" . "ell") 3) ("pos" "tape_addr" 7)
    ("last" ("core" . "last_q") 7) ("winner" "winner" 9)))))
(make-event (value (s14-public-check-service-word :serializer 2 *s14-fitted-validator-inputs* 's14-fitted-response-kind-transition)))
(make-event (value (s14-public-check-service-word :serializer 3 *s14-fitted-validator-inputs* 's14-fitted-response-low-transition)))
(make-event (value (s14-public-check-service-word :serializer 4 *s14-fitted-validator-inputs* 's14-fitted-response-high-transition)))
(make-event (value (s14-public-check-service-word :tx 0 *s14-fitted-validator-inputs* 's14-fitted-tx-counter-transition)))
(make-event (value (s14-public-check-service-word :tx 1 *s14-fitted-validator-inputs* 's14-fitted-tx-bit-transition)))
(make-event (value (s14-public-check-service-word :tx 3 *s14-fitted-validator-inputs* 's14-fitted-tx-busy-transition)))
(make-event (value (s14-public-check-service-word :serializer 0 *s14-fitted-completion-inputs* 's14-fitted-sending-transition)))
(make-event (value (s14-public-check-service-word :serializer 1 *s14-fitted-completion-inputs* 's14-fitted-tx-index-transition)))
(make-event (value (s14-public-check-service-word :tx 2 *s14-fitted-completion-inputs* 's14-fitted-tx-shift-transition)))
