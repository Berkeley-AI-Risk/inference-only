(in-package "SV")
(include-book "native-uart-routed-owner-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-native-retained-winner-word (prior)
  (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") prior) 0))

(local
 (defthmd s14-winner-direct-field-is-the-low-nine-bits
   (equal (svex-eval (s14-public-control-word '("winner" "winner" 9) :old) env)
          (s14-native-retained-winner-word env))
   :hints (("Goal"
     :in-theory (e/d (s14-native-retained-winner-word (:e s14-public-control-word)
                      (:e s14-public-register-key) svex-eval svexlist-eval svex-apply)
                     (svex-env-lookup 4vec-concat))
     :do-not-induct t))))

(local
 (defthmd s14-winner-delay-lookup-ignores-both-public-inputs
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
     (equal (svex-env-lookup key (list* (cons "service_rst_n" rst)
                                       (cons "uart_rx_d" rx) tail))
            (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local
 (defthmd s14-winner-physical-base-reads-the-old-delay
   (equal (svex-eval (s14-public-control-word '("winner" "winner" 9) :old)
                     (s14-public-native-base 1 rx prior))
          (s14-native-retained-winner-word prior))
   :hints (("Goal"
     :use ((:instance s14-winner-direct-field-is-the-low-nine-bits
              (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-native-retained-winner-word s14-public-native-base
              s14-public-base-env s14-winner-delay-lookup-ignores-both-public-inputs
              svex-env-lookup-of-append (:e s14-public-register-key) (:e svar-fix)
              (:e s14-machine-tables) (:e svar-p) (:e equal) (:e svex-env-boundp)
              (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-released-fitted-tape-winner-is-the-actual-delayed-winner-word
  (equal (m5d-tap-original-winner 9 prior rx) (s14-native-retained-winner-word prior))
  :hints (("Goal"
    :use (s14-actual-uart-winner-is-the-routed-tape-winner
          s14-winner-physical-base-reads-the-old-delay)
    :in-theory (union-theories '(s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
              (:e s14-physical-reply-metadata-sources) (:e svex-lookup)
              (:e s14-public-control-word))
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-matched-retained-winner-word-supplies-the-actual-terminal-tape-input
  (implies (implies (m5ds-source-commit (list 1 rx) rom ref)
              (equal (s14-native-retained-winner-word prior)
                     (cadr (m5ds-source-commit (list 1 rx) rom ref))))
    (m5ds-terminal-winner-input (list 1 rx) rom prior ref))
  :hints (("Goal"
    :use (s14-released-fitted-tape-winner-is-the-actual-delayed-winner-word)
    :in-theory (union-theories '(m5ds-terminal-winner-input (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
