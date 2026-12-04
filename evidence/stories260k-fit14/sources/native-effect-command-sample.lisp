(in-package "SV")
(include-book "native-effect-command-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-effect-reply-code-p (kind base)
 (let ((ports (s14-public-low-response-values base))) (and (equal (car ports) 1) (equal (cadr ports) kind))))
(local (defthmd s14-effect-constant-bit-test-evaluates
 (implies (natp k) (equal (svex-eval k env) k))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-p 4vec-fix)))))
(local (defthmd s14-effect-literal-response-selects-actual-decoded-byte
 (implies (natp kind)
   (equal (svex-eval (s14-effect-response-select kind yes no) env)
          (if (s14-effect-reply-code-p kind env) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :use ((:instance s14-public-transmit-prior-ports-or-state (idx 0) (replyp t))
                       (:instance s14-public-transmit-prior-ports-or-state (idx 1) (replyp t)))
    :in-theory (union-theories '(s14-effect-response-select s14-effect-fit-selects-on-real-four-valued-equality
        s14-effect-constant-bit-test-evaluates s14-public-tx-source-series s14-effect-reply-code-p
        nth (:e natp) (:e <) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-primary-reset-bit-is-literal
 (implies (bitp (svex-env-lookup "service_rst_n" env))
      (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) (svex-env-lookup "service_rst_n" env)))
 :hints (("Goal" :in-theory (enable bitp s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(defthmd s14-effect-actual-released-contacts-follow-fitted-reply-classification
 (b* ((rst 1) (base (s14-public-native-base rst rx prior))
      (pre (s14-public-native-pre prior rst rx)) (parked (s14-effect-physical-engine-stopped prior rst rx)))
  (implies (s14-fitted-owner-inputs-known prior rst rx)
    (and (equal (svex-env-lookup "chip/service/service_rst_n" pre) 1)
         (equal (svex-env-lookup "chip/service/n216_7" pre) (if (s14-effect-reply-code-p 130 base) 0 1))
         (implies parked
             (and (equal (svex-env-lookup "chip/service/done_Z" pre) 0)
                  (equal (svex-env-lookup "chip/service/n135_3" pre) (if (s14-effect-reply-code-p 128 base) 1 0)))))))
 :hints (("Goal" :use ((:instance s14-effect-certified-reset-pin (env (s14-public-native-base 1 rx prior)))
          (:instance s14-effect-certified-parked-done (env (s14-public-native-base 1 rx prior)))
          (:instance s14-effect-certified-clear-strobe (env (s14-public-native-base 1 rx prior)))
          (:instance s14-effect-certified-append-strobe (env (s14-public-native-base 1 rx prior)))
          (:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
          (:instance s14-effect-actual-idle-or-clear-selects-every-engine-clock-inhibit (rst 1))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/service_rst_n") (rst 1))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7") (rst 1))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n135_3") (rst 1))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/done_Z") (rst 1)))
    :in-theory (union-theories '(s14-effect-command-pair s14-fitted-owner-inputs-known
         s14-effect-fit-selects-on-real-four-valued-equality s14-effect-primary-reset-bit-is-literal
         s14-effect-literal-response-selects-actual-decoded-byte s14-effect-constant-bit-test-evaluates
         (:e s14-machine-tables) (:e svex-lookup) (:e natp) (:e bitp) (:e car) (:e cdr) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
