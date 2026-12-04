(in-package "SV")
(include-book "native-public-reply-front" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defthmd s14-uart-metadata-and-parser-read-one-physical-request
 (equal (s14-decoded-request-response-start (s14-fitted-service-request-inputs base))
        (s14-decoded-request-response-start (s14-fitted-metadata-env base)))
 :hints (("Goal" :in-theory (union-theories '(s14-decoded-request-response-start s14-fitted-service-request-inputs
   s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval (:e s14-public-parser-sources)
   (:e s14-physical-reply-metadata-sources) (:e svex-lookup)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-uart-rst-is-the-public-input
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup bitp 4vec-fix 4vec-p)))))
(defthmd s14-uart-base-and-command-cut-share-the-sampled-reset
 (b* ((base (s14-public-native-base rst rx prior)))
  (implies (bitp rst)
    (and (equal (svex-env-lookup "service_rst_n" base) rst)
         (equal (svex-env-lookup "rst_n" (s14-fitted-metadata-env base)) rst))))
 :hints (("Goal" :use ((:instance s14-uart-rst-is-the-public-input (params (cadddr (s14-machine-tables)))))
   :in-theory (union-theories '(s14-public-native-base s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
      (:e s14-physical-reply-metadata-sources) (:e svex-lookup) svex-eval svex-env-fastlookup (:e svex-kind) (:e svex-var->name))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-uart-legal-native-state-types-the-request-and-the-command-cut
 (b* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base)))
  (implies (and (bitp rst) (s14-native-legal-control-statep prior))
   (and (s14-fitted-owner-inputs-known prior rst rx)
        (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx))
        (s14-reply-classification-inputs-p env)
        (equal (s14-fitted-uart-word base) (s14-external-frame-response-word base)))))
 :hints (("Goal" :use (s14-uart-base-and-command-cut-share-the-sampled-reset
     s14-fitted-old-frontend-is-the-only-parser-invariant-for-replies
     s14-typed-native-control-registers-supply-every-owner-input-mask
     s14-actual-owner-registers-determine-the-source-prior-mode
     (:instance s14-real-uart-sample-is-the-entire-original-service-response (base (s14-public-native-base rst rx prior)))
     (:instance s14-real-reply-fields-are-known-when-the-parser-is-valid (env (s14-public-native-base rst rx prior))))
   :in-theory (union-theories '(s14-native-legal-control-statep s14-fitted-metadata-env s14-fitted-owner-inputs-known)
               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-uart-metadata-owner-is-the-same-physical-control-register
 (b* ((env (s14-fitted-metadata-env base))
      (mode (s14-public-mode-state-from-env (s14-public-mode-inputs base))))
   (and (equal (svex-env-lookup "busy" env) (car mode))
        (equal (svex-env-lookup "sending" env) (cadr mode))
        (equal (svex-env-lookup "length" env) (caddr mode))))
 :hints (("Goal" :in-theory (union-theories '(s14-fitted-metadata-env s14-public-mode-state-from-env
       s14-public-vals-by-name s14-public-mode-inputs svex-env-lookup-of-svex-alist-eval
       (:e s14-public-packed-mode-sources) (:e s14-physical-reply-metadata-sources) (:e svex-lookup)
       (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer
 (b* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base))
      (mode (s14-fitted-public-mode prior)))
  (implies (s14-fitted-owner-inputs-known prior rst rx)
    (and (equal (svex-env-lookup "busy" env) (car mode))
         (equal (svex-env-lookup "sending" env) (caar (s14-fitted-transmitter-view prior)))
         (equal (svex-env-lookup "length" env) (caddr mode)))))
 :hints (("Goal" :use ((:instance s14-uart-metadata-owner-is-the-same-physical-control-register
         (base (s14-public-native-base rst rx prior)))
       (:instance s14-native-prior-sending-is-shared-by-owner-and-serializer (env (s14-public-native-base rst rx prior)))
       s14-actual-owner-registers-determine-the-source-prior-mode
       s14-transmitter-view-depends-only-on-prior-native-registers)
    :in-theory (union-theories '(s14-fitted-owner-prior-mode) (theory 'minimal-theory))
    :do-not-induct t)))
(defthmd s14-uart-physical-receiver-and-parser-publish-the-reference-byte-and-prefix
 (b* ((env (s14-fitted-metadata-env base)) (front (s14-front-view (s14-native-front-view base))))
   (and (equal (and (eql (svex-env-lookup "rx_valid" env) 1) (svex-env-lookup "rx_byte" env))
               (nth 6 (car front)))
        (equal (s14-prefix (svex-env-lookup "rx_index" env) (svex-env-lookup "opcode" env)
                    (svex-env-lookup "low_byte" env) (svex-env-lookup "high_byte" env))
               (cadr front))))
 :hints (("Goal" :in-theory (union-theories '(s14-fitted-metadata-env s14-front-view s14-native-front-view
       s14-fitted-receiver-view s14-native-parser-view s14-rx-decode s14-decoded-prefix
       s14-public-read-fields svex-env-lookup-of-svex-alist-eval (:e s14-physical-reply-metadata-sources)
       (:e svex-lookup) (:e s14-public-previous-term) nth (:e zp) (:e binary-+) (:e endp)
       (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-uart-ghost-phase-determines-the-physical-sending-register
 (implies (s14-ghost-agrees transmitter phase)
   (equal (caar transmitter) (if (s14-ghost-view phase) 1 0)))
 :hints (("Goal" :cases ((consp phase))
        :in-theory (union-theories '(s14-ghost-agrees s14-ghost-view s14-ghost-frame s14-ghost-valid
                s14-ref-phase s14-idle-transmitterp s14-frame-state car-cons cdr-cons)
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
