(in-package "SV")
(include-book "native-effect-tape-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-token-value" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-decoded-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-effect-eval-joined-physical-wide-word
 (implies (natp n)
    (equal (svex-eval (svex-call 'concat (list n a b)) env)
           (4vec-concat n (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val 4vec-p 4vec-fix)))))
(local (defthmd s14-effect-fitted-source-field-address-and-data
 (let ((env (s14-fitted-metadata-env base)))
  (and (equal (svex-eval (s14-effect-metadata-term "length") base) (svex-env-lookup "length" env))
       (equal (svex-eval (s14-effect-low-token-term) base)
          (4vec-concat 8 (svex-env-lookup "low_byte" env) (4vec-concat 1 (svex-env-lookup "high_byte" env) 0)))))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-low-token-term s14-effect-metadata-term
         s14-public-limit-term s14-effect-eval-joined-physical-wide-word s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
         (:e natp) (:e s14-physical-reply-metadata-sources) (:e svex-lookup)
         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-accepted-tape-strobe-is-one
 (let* ((base (s14-public-native-base 1 rx prior)) (pre (s14-public-native-pre prior 1 rx)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-physical-engine-stopped prior 1 rx)
              (s14-effect-good-parked-append base))
      (equal (svex-env-lookup "chip/service/n135_3" pre) 1)))
 :hints (("Goal" :use (s14-effect-actual-released-contacts-follow-fitted-reply-classification
      (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append (rst 1))
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1)))
     :in-theory (union-theories '(s14-effect-good-parked-append (:e bitp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-accepted-observed-word-terms-match-length-and-original-token
 (let* ((base (s14-public-native-base 1 rx prior)) (env (s14-fitted-metadata-env base)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-physical-engine-stopped prior 1 rx)
              (s14-effect-good-parked-append base))
    (and (equal (svex-eval (s14-effect-word-expression (s14-effect-tape-bits nil)) base) (svex-env-lookup "length" env))
         (equal (svex-eval (s14-effect-word-expression (s14-effect-tape-bits t)) base)
                (acl2::tp-token (s14-uart-received-command env))))))
 :hints (("Goal" :use (s14-effect-accepted-tape-strobe-is-one
    (:instance s14-effect-fitted-source-field-address-and-data (base (s14-public-native-base 1 rx prior)))
    (:instance s14-effect-eight-tape-address-bits-are-the-old-length (env (s14-public-native-base 1 rx prior)))
    (:instance s14-effect-nine-active-tape-data-bits-are-the-parser-token (env (s14-public-native-base 1 rx prior)))
    (:instance s14-effect-actual-idle-or-clear-selects-every-engine-clock-inhibit (rst 1))
    (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
    (:instance s14-effect-accepted-word-equals-the-original-reference-token-with-its-full-value
        (env (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
        (length (svex-env-lookup "length" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))))
    (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n135_3") (rst 1)))
   :in-theory (union-theories '(s14-fitted-owner-inputs-known s14-effect-tape-pair s14-effect-fit-selects-on-real-four-valued-equality
        s14-effect-good-parked-append (:e s14-machine-tables) (:e svex-lookup) (:e bitp)
        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-effect-token-is-a-natural (natp (acl2::tp-token frame))
    :hints (("Goal" :in-theory (enable acl2::tp-token)))))
(local (defthmd s14-effect-with-public-inputs-length-is-natural
 (implies (s14-reply-classification-inputs-p env) (natp (svex-env-lookup "length" env)))
 :hints (("Goal" :in-theory (enable s14-reply-classification-inputs-p unsigned-byte-p integer-range-p)))))
(local (defthm s14-effect-add-zero-to-natural-address (implies (integerp a) (equal (+ a 0) a))))
(defthmd s14-effect-physical-tape-event-names-m1-address-and-token-on-every-accepted-append
 (let* ((base (s14-public-native-base 1 rx prior)) (pre (s14-public-native-pre prior 1 rx)) (env (s14-fitted-metadata-env base)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-physical-engine-stopped prior 1 rx)
              (s14-effect-good-parked-append base))
    (equal (s14-effect-observed-tape-event edge pre)
           (list :write edge (list :tape (svex-env-lookup "length" env)) (acl2::tp-token (s14-uart-received-command env))))))
 :hints (("Goal" :use (s14-effect-accepted-observed-word-terms-match-length-and-original-token
      (:instance s14-effect-token-is-a-natural (frame (s14-uart-received-command (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))))
      (:instance s14-effect-with-public-inputs-length-is-natural (env (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
      (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit (wires (s14-effect-tape-bits nil)) (rst 1))
      (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit (wires (s14-effect-tape-bits t)) (rst 1)))
    :in-theory (union-theories '(s14-effect-tape-bits s14-snapshot-classify-strobes s14-effect-observed-tape-event
        s14-lane-address s14-lane-word s14-probe-address (:e nth) (:e member-equal) (:e car) (:e cdr) (:e nfix) (:e bitp)
        s14-effect-add-zero-to-natural-address acl2::unicity-of-0 acl2::fix natp (:e s14-effect-word-contacts-listed)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
