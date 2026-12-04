(in-package "SV")
(include-book "native-public-reply-stream" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-front-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-owner-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-control-reset-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defthmd s14-decoded-response-parser-is-the-actual-five-prior-registers
 (equal (s14-reply-parser-valid (s14-fitted-metadata-env base)) (s14-parserp (s14-native-parser-view base)))
 :hints (("Goal" :in-theory (union-theories '(s14-reply-parser-valid s14-parserp s14-fitted-metadata-env
       s14-native-parser-view s14-public-read-fields svex-env-lookup-of-svex-alist-eval
       (:e s14-physical-reply-metadata-sources) (:e svex-lookup) (:e s14-public-previous-term)
       nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-valid-front-view-has-valid-parser
 (implies (s14-frontp (s14-native-front-view prior)) (s14-parserp (s14-native-parser-view prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-frontp s14-native-front-view car-cons cdr-cons) (theory 'minimal-theory))
                :do-not-induct t))))
(defthmd s14-fitted-old-frontend-is-the-only-parser-invariant-for-replies
 (implies (s14-frontp (s14-native-front-view prior))
          (s14-reply-parser-valid (s14-fitted-metadata-env (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use (s14-valid-front-view-has-valid-parser
                       (:instance s14-decoded-response-parser-is-the-actual-five-prior-registers
                         (base (s14-public-native-base rst rx prior)))
                       s14-fitted-parser-view-is-from-the-previous-board-registers)
          :in-theory (theory 'minimal-theory) :do-not-induct t)))
(defun s14-reply-control-invariants (samples prior)
 (if (endp samples) t
  (b* ((rst (caar samples)) (rx (cadar samples)))
    (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
         (s14-reply-control-invariants (cdr samples) (s14-public-native-high prior rst rx))))))
(defthmd s14-prior-native-control-invariants-supply-the-entire-uart-history
 (implies (s14-reply-control-invariants samples prior)
          (and (s14-native-uart-control-history-known samples prior)
               (s14-native-reply-parser-history-valid samples prior)))
 :hints (("Goal" :induct (s14-reply-control-invariants samples prior)
   :in-theory (union-theories '(s14-reply-control-invariants s14-native-legal-control-statep s14-native-uart-control-history-known
        s14-native-reply-parser-history-valid s14-fitted-old-frontend-is-the-only-parser-invariant-for-replies
        s14-typed-native-control-registers-supply-every-owner-input-mask
        s14-actual-owner-registers-determine-the-source-prior-mode)
       (theory 'minimal-theory)))))
(defthmd s14-fitted-transmitter-from-powerup-matches-the-decoded-public-uart-service
 (let ((after (s14-public-native-high cold 0 rx)))
  (implies (and (bitp rx) (s14-reply-control-invariants samples after))
    (equal (s14-native-uart-pin-history (cons (list 0 rx) samples) cold)
           (cons 1 (s14-uart-reference-trace nil (s14-native-decoded-response-stream samples after))))))
 :hints (("Goal" :use (s14-fitted-uart-from-reset-follows-the-decoded-command-and-completion-history
       (:instance s14-prior-native-control-invariants-supply-the-entire-uart-history
         (prior (s14-public-native-high cold 0 rx))))
       :in-theory (theory 'minimal-theory) :do-not-induct t)))
