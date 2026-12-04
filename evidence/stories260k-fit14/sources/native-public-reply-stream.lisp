(in-package "SV")
(include-book "native-public-reply-payload" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-reply-pulse" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-response-start" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-reply-types" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-tx-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-fitted-service-request-inputs (base)
 (svex-alist-eval (s14-public-parser-sources) base))
(defund s14-external-frame-response-word (base)
 (b* ((pulse (s14-decoded-request-response-start (s14-fitted-service-request-inputs base)))
      (reply (s14-decoded-service-reply (s14-fitted-metadata-env base))))
   (s14-encode-fitted-uart-sample (svex-env-lookup "service_rst_n" base) pulse
         (if (eql pulse 1) (car reply) 0) (cadr reply))))
(local (defthmd s14-one-physical-parser-supplies-the-strobe-and-payload-conditions
 (implies (s14-reply-classification-inputs-p (s14-fitted-metadata-env base))
          (s14-decodable-service-request-p (s14-fitted-service-request-inputs base)))
 :hints (("Goal" :in-theory (union-theories '(s14-reply-classification-inputs-p s14-decodable-service-request-p
         s14-fitted-metadata-env s14-fitted-service-request-inputs svex-env-lookup-of-svex-alist-eval
         (:e s14-physical-reply-metadata-sources) (:e s14-public-parser-sources) (:e svex-lookup))
               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-fitted-reply-launch-uses-the-decoded-service-command
 (b* ((parser (s14-fitted-service-request-inputs base)))
  (implies (and (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*) (s14-decodable-service-request-p parser))
     (equal (car (s14-public-low-response-values base)) (s14-decoded-request-response-start parser))))
 :hints (("Goal" :use ((:instance s14-real-reply-pulse-is-the-original-parser-dispatch (env base))
    (:instance s14-original-reply-strobe-follows-the-decoded-service-frame (env (s14-fitted-service-request-inputs base))))
    :in-theory (union-theories '(s14-fitted-service-request-inputs) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-real-uart-sample-is-the-entire-original-service-response
 (implies (and (bitp (svex-env-lookup "service_rst_n" base)) (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*)
               (s14-reply-parser-valid (s14-fitted-metadata-env base)))
   (equal (s14-fitted-uart-word base) (s14-external-frame-response-word base)))
 :hints (("Goal" :use (s14-real-uart-sample-carries-the-decoded-frame-and-completion
       s14-fitted-reply-launch-uses-the-decoded-service-command
       s14-one-physical-parser-supplies-the-strobe-and-payload-conditions
       (:instance s14-real-reply-fields-are-known-when-the-parser-is-valid (env base)))
   :in-theory (union-theories '(s14-external-frame-response-word s14-decoded-reply-uart-word s14-fitted-metadata-env)
                 (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun s14-native-decoded-response-stream (samples prior)
 (if (endp samples) nil
  (b* ((rst (caar samples)) (rx (cadar samples))
       (base (s14-public-native-base rst rx prior)))
   (cons (s14-external-frame-response-word base)
         (s14-native-decoded-response-stream (cdr samples) (s14-public-native-high prior rst rx))))))
(defun s14-native-reply-parser-history-valid (samples prior)
 (if (endp samples) t
  (b* ((rst (caar samples)) (rx (cadar samples))
       (base (s14-public-native-base rst rx prior)))
   (and (s14-reply-parser-valid (s14-fitted-metadata-env base))
        (s14-native-reply-parser-history-valid (cdr samples) (s14-public-native-high prior rst rx))))))
(local (defthmd s14-lookup-response-sample-reset-from-general-base
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup bitp 4vec-fix 4vec-p)))))
(local (defthmd s14-real-reply-stream-uses-the-sampled-reset
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance s14-lookup-response-sample-reset-from-general-base (params (cadddr (s14-machine-tables)))))
   :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))))))
(defthmd s14-every-authenticated-response-word-is-the-original-service-command-result
 (implies (and (s14-native-uart-control-history-known samples prior)
               (s14-native-reply-parser-history-valid samples prior))
   (equal (s14-native-authenticated-replies samples prior) (s14-native-decoded-response-stream samples prior)))
 :hints (("Goal" :induct (s14-native-decoded-response-stream samples prior)
   :in-theory (union-theories '(s14-native-authenticated-replies s14-native-decoded-response-stream
                      s14-native-uart-control-history-known s14-native-reply-parser-history-valid
                      s14-fitted-owner-inputs-known s14-real-reply-stream-uses-the-sampled-reset
                      s14-real-uart-sample-is-the-entire-original-service-response)
               (theory 'minimal-theory)))))
(defthmd s14-fitted-uart-from-reset-follows-the-decoded-command-and-completion-history
 (let ((after (s14-public-native-high cold 0 rx)))
  (implies (and (bitp rx) (s14-native-uart-control-history-known samples after)
                (s14-native-reply-parser-history-valid samples after))
    (equal (s14-native-uart-pin-history (cons (list 0 rx) samples) cold)
           (cons 1 (s14-uart-reference-trace nil (s14-native-decoded-response-stream samples after))))))
 :hints (("Goal" :use (s14-first-reset-and-every-subsequent-postedge-match-the-m1-uart
      (:instance s14-every-authenticated-response-word-is-the-original-service-command-result
          (prior (s14-public-native-high cold 0 rx))))
     :in-theory (theory 'minimal-theory) :do-not-induct t)))
