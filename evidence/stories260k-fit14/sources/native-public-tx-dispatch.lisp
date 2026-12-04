(in-package "SV")
(include-book "native-public-transmit-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(assert-event (equal (svex-lookup "sending" (s14-public-packed-mode-sources)) (s14-public-tx-source-term nil 0)))
(defthmd s14-native-prior-sending-is-shared-by-owner-and-serializer
 (equal (cadr (s14-public-mode-state-from-env (s14-public-mode-inputs env))) (caar (s14-fitted-transmitter-view env)))
 :hints (("Goal" :use ((:instance s14-public-transmit-prior-ports-or-state (replyp nil) (idx 0)))
   :in-theory (union-theories '(s14-public-mode-state-from-env s14-public-vals-by-name s14-public-mode-inputs
       s14-public-tx-source-series svex-env-lookup-of-svex-alist-eval
      (:e s14-public-packed-mode-sources) (:e svex-lookup) (:e s14-public-tx-source-term)
      (:e natp) (:e car) (:e cdr) (:e endp) car-cons cdr-cons nth (:e zp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(make-event
 (b* ((lhs (s14-public-tx-source-term t 0)) (rhs (s14-public-pre-contact "chip/service/respond"))
      (p (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) *s14-fitted-completion-inputs*)))
  (value `(defthmd s14-serializer-pulse-is-the-fitted-dispatch-line
   (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
       (equal (car (s14-public-low-response-values env)) (svex-eval (s14-public-pre-contact "chip/service/respond") env)))
   :hints (("Goal" :use ((:instance s14-public-transmit-prior-ports-or-state (replyp t) (idx 0))
       (:instance s14-public-verified-outputs-agree (lhs (s14-public-tx-source-term t 0))
         (rhs (s14-public-pre-contact "chip/service/respond")) (masks *s14-fitted-completion-inputs*) (proof ',p)))
       :in-theory (union-theories '(s14-public-tx-source-series nth (:e zp) (:e natp) (:e s14-public-tx-source-term)
        (:e s14-public-pre-contact) (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(local (defthmd s14-four-owner-mode-inputs-complete
 (equal (list (car (s14-public-mode-state-from-env cut)) (cadr (s14-public-mode-state-from-env cut))
      (caddr (s14-public-mode-state-from-env cut)) (cadddr (s14-public-mode-state-from-env cut)))
        (s14-public-mode-state-from-env cut))
 :hints (("Goal" :in-theory (union-theories '(s14-public-mode-state-from-env s14-public-vals-by-name
     (:e endp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthm s14-transmit-ready-word-is-an-integer
 (integerp (s14-public-word-from-mode-env fields env)) :rule-classes :type-prescription
 :hints (("Goal" :induct (s14-public-word-from-mode-env fields env) :in-theory (enable s14-public-word-from-mode-env)))))
(local (defthmd s14-owner-ninth-row-output
 (equal (nth 8 row) (car (cddddr (cddddr row))))
 :hints (("Goal" :expand ((nth 8 row) (nth 7 (cdr row)) (nth 6 (cddr row))
     (nth 5 (cdddr row)) (nth 4 (cddddr row)) (nth 3 (cdr (cddddr row)))
     (nth 2 (cddr (cddddr row))) (nth 1 (cdddr (cddddr row)))
     (nth 0 (cddddr (cddddr row)))) :in-theory (enable nth) :do-not-induct t))))
(local (defthmd s14-owner-suppression-from-its-output-row
 (implies (and (s14-mode-checks s word row) (equal (cadr s) 1)) (equal (nth 8 row) 0))
 :hints (("Goal" :in-theory (e/d (s14-mode-checks s14-owner-ninth-row-output)
             (s14-mode-valid take)) :do-not-induct t))))
(local (defthmd s14-mode-has-one-bit-prior-sending
 (implies (s14-mode-valid (list busy sending length cached)) (bitp sending))
 :hints (("Goal" :in-theory (union-theories '(s14-mode-valid car-cons cdr-cons)
                                            (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-valid-output-owner-suppresses-reply
 (b* ((s (list busy sending length cached)) (row (s14-mode-row s word)))
 (implies (and (s14-mode-valid s) (integerp word))
       (and (bitp sending) (implies (eql sending 1) (equal (nth 8 row) 0)))))
 :hints (("Goal" :use (s14-connected-service-modes-one-clock s14-mode-has-one-bit-prior-sending
    (:instance s14-owner-suppression-from-its-output-row (s (list busy sending length cached))
          (row (s14-mode-row (list busy sending length cached) word))))
   :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-fitted-active-serializer-cannot-receive-a-replacement-reply
 (b* ((base (s14-public-native-base rst rx prior)) (s (s14-fitted-transmitter-view base))
      (pulse (car (s14-public-low-response-values base))))
  (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx)
                (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx)))
           (or (eql (caar s) 0) (eql pulse 0))))
 :hints (("Goal" :use (s14-real-clock-respond-matches-packed-ownership
     (:instance s14-serializer-pulse-is-the-fitted-dispatch-line (env (s14-public-native-base rst rx prior)))
     (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/respond"))
     (:instance s14-native-prior-sending-is-shared-by-owner-and-serializer (env (s14-public-native-base rst rx prior)))
     (:instance s14-four-owner-mode-inputs-complete (cut (s14-public-mode-inputs (s14-public-native-base rst rx prior))))
     (:instance s14-valid-output-owner-suppresses-reply
      (busy (car (s14-fitted-owner-prior-mode prior rst rx))) (sending (cadr (s14-fitted-owner-prior-mode prior rst rx)))
      (length (caddr (s14-fitted-owner-prior-mode prior rst rx))) (cached (cadddr (s14-fitted-owner-prior-mode prior rst rx)))
      (word (s14-public-control-word-from-env (s14-public-mode-inputs (s14-public-native-base rst rx prior))))))
    :in-theory (union-theories '(s14-fitted-owner-row s14-public-packed-mode-row s14-fitted-owner-inputs-known
        s14-fitted-owner-prior-mode s14-public-control-word-from-env (:type-prescription s14-transmit-ready-word-is-an-integer)
        bitp (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
