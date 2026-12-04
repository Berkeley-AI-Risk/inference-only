(in-package "SV")
(include-book "native-effect-m1-commands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "native-effect-command-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-effect-old-parser-typed-for-real-strobe
 (implies (s14-reply-classification-inputs-p (s14-fitted-metadata-env base))
          (s14-decodable-service-request-p (s14-fitted-service-request-inputs base)))
 :hints (("Goal" :in-theory (union-theories '(s14-reply-classification-inputs-p s14-decodable-service-request-p
         s14-fitted-metadata-env s14-fitted-service-request-inputs svex-env-lookup-of-svex-alist-eval
         (:e s14-physical-reply-metadata-sources) (:e s14-public-parser-sources) (:e svex-lookup))
               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-selected-physical-reply-code-is-the-m1-dispatch-descriptor
 (let* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base)) (d (s14-uart-descriptor-at-cut env)))
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior))
     (equal (s14-effect-reply-code-p code base) (and (consp d) (equal (car d) code)))))
 :hints (("Goal" :use (s14-uart-legal-native-state-types-the-request-and-the-command-cut
      s14-done-never-overrides-clear-and-never-occurs-without-an-owner
      (:instance s14-uart-parser-accepted-descriptor-contains-the-original-m1-opcode-and-token
         (env (s14-fitted-metadata-env (s14-public-native-base rst rx prior))))
      (:instance s14-effect-old-parser-typed-for-real-strobe (base (s14-public-native-base rst rx prior)))
      (:instance s14-fitted-reply-launch-uses-the-decoded-service-command (base (s14-public-native-base rst rx prior)))
      (:instance s14-uart-metadata-and-parser-read-one-physical-request (base (s14-public-native-base rst rx prior)))
      (:instance s14-native-status-and-token-equal-the-decoded-frame-and-completion (base (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-effect-reply-code-p s14-uart-decoder-agrees s14-fitted-owner-inputs-known
        s14-uart-descriptor-at-cut s14-m1-dispatch-reply car-cons cdr-cons (:e car) (:e consp))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append
 (let* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base))
        (frame (s14-uart-received-command env)) (busy (equal (svex-env-lookup "busy" env) 1))
        (length (svex-env-lookup "length" env)))
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior))
    (and (equal (s14-effect-reply-code-p 130 base) (s14-effect-m1-clear-p frame))
         (equal (s14-effect-reply-code-p 128 base) (and (not busy) (s14-effect-m1-good-append-p frame length))))))
 :hints (("Goal" :use ((:instance s14-effect-selected-physical-reply-code-is-the-m1-dispatch-descriptor (code 130))
                       (:instance s14-effect-selected-physical-reply-code-is-the-m1-dispatch-descriptor (code 128)))
    :in-theory (union-theories '(s14-uart-descriptor-at-cut s14-m1-dispatch-reply
      s14-effect-m1-clear-p s14-effect-m1-good-append-p car-cons cdr-cons (:e car) (:e consp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
