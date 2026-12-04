(in-package "SV")
(include-book "native-uart-owner-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-m1-uart-commands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-front-owner-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(defun s14-uart-native-finish-driver ()
 (s14-public-control-word '("done" "done_Z" 1) :low))
(defun s14-uart-native-busy-driver ()
 (s14-public-control-word '("busy" "busy_Z" 1) :old))
(defun s14-uart-qualified-finish-driver ()
 (svex-call 'bitand (list (s14-uart-native-finish-driver)
    (svex-call 'bitand (list (s14-uart-native-busy-driver) (s14-public-pre-contact "chip/service/n216_7"))))))
(make-event
 (b* ((lhs (s14-uart-native-finish-driver)) (rhs (s14-uart-qualified-finish-driver))
      (receipt (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) *s14-fitted-completion-inputs*)))
  (value `(defthmd s14-native-completion-is-physically-dominated-by-owner-and-clear-permit
   (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
      (equal (svex-eval (s14-uart-native-finish-driver) env)
             (svex-eval (s14-uart-qualified-finish-driver) env)))
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
            (lhs (s14-uart-native-finish-driver)) (rhs (s14-uart-qualified-finish-driver))
            (masks *s14-fitted-completion-inputs*) (proof ',receipt)))
     :in-theory (union-theories '((:e s14-uart-native-finish-driver) (:e s14-uart-qualified-finish-driver)
           (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
)
(local (defthmd s14-uart-qualification-on-an-arbitrary-snapshot
 (implies (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*)
    (b* ((env (s14-fitted-metadata-env base))
         (done (svex-env-lookup "done" env)) (busy (svex-env-lookup "busy" env)))
      (equal done (4vec-bitand done (4vec-bitand busy (svex-eval (s14-public-pre-contact "chip/service/n216_7") base))))))
 :hints (("Goal" :use ((:instance s14-native-completion-is-physically-dominated-by-owner-and-clear-permit (env base)))
     :in-theory (e/d (s14-uart-qualified-finish-driver s14-uart-native-finish-driver s14-uart-native-busy-driver
           s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval svex-eval svexlist-eval svex-apply)
            (s14-public-control-word s14-public-pre-contact))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-uart-source-sample-uses-the-real-received-command
 (b* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base))
      (front (s14-front-view (s14-native-front-view prior)))
      (sample (s14-native-front-sample rst rx (s14-native-parser-source-inputs base))))
  (implies (bitp rst)
   (equal (car (s14-ref-clear-step front sample)) (if (s14-clear-frame-p (s14-uart-received-command env)) 1 0))))
 :hints (("Goal" :use (s14-uart-base-and-command-cut-share-the-sampled-reset
         s14-fitted-front-view-is-a-view-of-the-prior-registers
         (:instance s14-uart-physical-receiver-and-parser-publish-the-reference-byte-and-prefix
           (base (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-ref-clear-step s14-uart-received-command s14-uart-current-prefix s14-uart-old-valid-byte
        s14-native-front-sample s14-native-parser-source-inputs s14-fitted-metadata-env
        svex-env-lookup-of-svex-alist-eval (:e s14-public-parser-sources) (:e s14-physical-reply-metadata-sources)
        (:e svex-lookup) nth (:e zp) (:e binary-+) car-cons cdr-cons)
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-done-never-overrides-clear-and-never-occurs-without-an-owner
 (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior))
   (s14-uart-qualified-completion (s14-fitted-metadata-env (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use (s14-native-serial-and-owner-control-step
      s14-uart-legal-native-state-types-the-request-and-the-command-cut
      s14-uart-source-sample-uses-the-real-received-command
      (:instance s14-uart-qualification-on-an-arbitrary-snapshot (base (s14-public-native-base rst rx prior)))
      (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7")))
   :in-theory (union-theories '(s14-uart-qualified-completion s14-native-legal-control-statep
       s14-fitted-owner-inputs-known s14-reply-classification-inputs-p bitp
       s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
       mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e s14-machine-tables) (:e svex-lookup)
       (:e 4vec-concat) (:e 4vec-bitnot) (:e 4vec-bitand) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
