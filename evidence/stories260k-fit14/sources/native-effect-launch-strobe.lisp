(in-package "SV")
(include-book "native-effect-owner-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-tape-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(defund s14-effect-received-frame-strobe ()
 (s14-effect-when-equal (s14-public-limit-term 1 (svex-var "service_rst_n")) 1
   (s14-effect-when-equal (s14-effect-metadata-term "sending") 0
      (s14-effect-when-equal (s14-effect-metadata-term "rx_valid") 1
         (s14-effect-when-equal (s14-effect-metadata-term "rx_index") 4 1 0) 0) 0) 0))
(defund s14-effect-launch-pair ()
 (let ((busy (s14-public-pre-contact "chip/service/busy_Z"))
       (next (s14-effect-post-contact "chip/service/busy_Z"))
       (old (s14-effect-metadata-term "busy"))
       (pulse (s14-public-tx-source-term t 0)))
  (list (s14-effect-when-equal busy 0 (s14-effect-when-equal next 1 1 0) 0)
        (s14-effect-when-equal old 0 (s14-effect-when-equal (s14-effect-received-frame-strobe) 1
                            (s14-effect-when-equal pulse 0 1 0) 0) 0))))
(make-event
 (b* ((pair (s14-effect-launch-pair))
      (receipt (s14-public-proof-for-difference (s14-public-bit-difference (car pair) (cadr pair)) *s14-fitted-completion-inputs*)))
  (value `(defthmd s14-effect-native-busy-rises-iff-an-idle-complete-request-launches-without-reply
    (implies (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*)
      (equal (svex-eval (car (s14-effect-launch-pair)) base) (svex-eval (cadr (s14-effect-launch-pair)) base)))
    :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (car (s14-effect-launch-pair)))
        (rhs (cadr (s14-effect-launch-pair))) (masks *s14-fitted-completion-inputs*) (proof ',receipt) (env base)))
      :in-theory (union-theories '((:e s14-effect-launch-pair) (:e car) (:e cdr) (:e s14-public-bit-difference)
         (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof)) (theory 'minimal-theory)) :do-not-induct t))))))
(defund s14-effect-after-busy-pair ()
 (let ((next (s14-effect-post-contact "chip/service/busy_Z")))
  (list next (s14-effect-when-equal next 1 1 0))))
(make-event
 (b* ((pair (s14-effect-after-busy-pair))
      (receipt (s14-public-proof-for-difference (s14-public-bit-difference (car pair) (cadr pair)) *s14-fitted-completion-inputs*)))
  (value `(defthm s14-effect-next-fitted-busy-contact-is-one-known-bit
    (implies (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*)
      (equal (svex-eval (car (s14-effect-after-busy-pair)) base) (svex-eval (cadr (s14-effect-after-busy-pair)) base)))
    :rule-classes nil
    :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (car (s14-effect-after-busy-pair)))
        (rhs (cadr (s14-effect-after-busy-pair))) (masks *s14-fitted-completion-inputs*) (proof ',receipt) (env base)))
      :in-theory (union-theories '((:e s14-effect-after-busy-pair) (:e car) (:e cdr) (:e s14-public-bit-difference)
         (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof)) (theory 'minimal-theory)) :do-not-induct t))))))
