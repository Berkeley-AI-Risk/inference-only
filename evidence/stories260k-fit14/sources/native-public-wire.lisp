(in-package "SV")
(include-book "native-public-transmitter" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(defund s14-public-uart-pin-form ()
 (s14-public-rising-form (svex-lookup "uart_tx" (caddr (s14-machine-tables)))
                         (car (s14-machine-tables)) (cadddr (s14-machine-tables))))
(defund s14-public-tx-source-wire-form ()
 (b* ((pins (s14-public-terms-of-fields *s14-public-tx-state* :high)))
  (with-fast-alist pins (svex-rewrite-top (svex-subst (cadr *s14-tx-outputs*) pins)))))
(make-event
 (b* ((a (s14-public-uart-pin-form)) (b (s14-public-tx-source-wire-form))
      (p (s14-public-proof-for-difference (s14-public-bit-difference a b) *s14-fitted-completion-inputs*)))
 (value `(defthmd s14-actual-board-uart-pin-equals-source-wire-after-the-rising-edge
   (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
     (equal (svex-eval (s14-public-uart-pin-form) env)
            (svex-eval (s14-public-tx-source-wire-form) env)))
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
      (lhs (s14-public-uart-pin-form)) (rhs (s14-public-tx-source-wire-form))
      (masks *s14-fitted-completion-inputs*) (proof ',p)))
     :in-theory (union-theories '((:e s14-public-uart-pin-form) (:e s14-public-tx-source-wire-form)
        (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
        (theory 'minimal-theory)) :do-not-induct t))))))
(defun s14-public-native-post (prior rst rx)
 (b* (((mv & & post) (s14-native-observed-rise prior (list rst rx)))) post))
(local (defthm s14-public-real-uart-key-exists
 (svex-lookup "uart_tx" (caddr (s14-machine-tables)))
 :rule-classes :type-prescription
 :hints (("Goal" :in-theory (union-theories '((:e s14-machine-tables) (:e svex-lookup)
          (:e cdr) (:e car)) (theory 'minimal-theory))))))
(defthmd s14-physical-postedge-pin-from-real-clock
 (implies (and (bitp rst) (bitp rx))
  (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
    (svex-eval (s14-public-uart-pin-form) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-public-rising-form-meaning
     (rhs (svex-lookup "uart_tx" (caddr (s14-machine-tables))))
     (seq (car (s14-machine-tables))) (params (cadddr (s14-machine-tables)))))
     :in-theory (union-theories '(s14-public-uart-pin-form s14-public-native-base s14-public-base-env
           s14-public-native-post s14-native-observed-rise s14-native-half-clock
           svex-env-lookup-of-svex-alist-eval s14-public-static-params-are-an-env
           s14-public-real-uart-key-exists car-cons cdr-cons mv-nth (:e mv-nth) (:e zp))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
