(in-package "SV")
(include-book "native-busy-clock-equations" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-public-busy" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-busy-one-bit-expression-is-its-physical-width
   (equal (svex-eval (s14-public-limit-term 1 term) env)
          (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply)
                     (4vec-concat))))))

(local
 (defthmd s14-busy-pin-and-select-have-their-four-valued-meaning
   (and (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
        (equal (svex-eval (svex-call '? (list test then else)) env)
               (4vec-? (svex-eval test env) (svex-eval then env) (svex-eval else env))))
   :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply)
                                 (4vec-? svex-env-lookup))))))

(local
 (defthmd s14-busy-injection-does-not-change-an-unrelated-delay-key
   (implies (and (not (equal (svar-fix k) "service_rst_n"))
                 (not (equal (svar-fix k) "uart_rx_d")))
     (equal (svex-env-lookup k
              (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) prior))
            (svex-env-lookup k prior)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local
 (defthmd s14-busy-mode-word-is-the-delayed-register-low-bit
   (equal (s14-physical-owner-field :busy env)
          (4vec-concat 1 (svex-env-lookup (s14-public-register-key "busy_Z") env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-physical-owner-field s14-public-control-word s14-public-limit-term
            (:e s14-public-mode-location) svex-eval svexlist-eval svex-apply)
           (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(local
 (defthmd s14-busy-evaluation-at-the-board-cut-samples-the-prior-register
   (equal (svex-eval (s14-public-control-word '("busy" "busy_Z" 1) :old)
                    (s14-public-native-base rst rx prior))
          (s14-physical-owner-field :busy prior))
   :hints (("Goal"
     :use ((:instance s14-busy-mode-word-is-the-delayed-register-low-bit
              (env (s14-public-native-base rst rx prior)))
           (:instance s14-busy-mode-word-is-the-delayed-register-low-bit (env prior)))
     :in-theory (union-theories '(s14-physical-owner-field s14-public-native-base
          s14-public-base-env s14-busy-injection-does-not-change-an-unrelated-delay-key
          svex-env-lookup-of-append (:e s14-public-register-key) (:e svar-p) (:e svar-fix)
          (:e s14-public-mode-location) (:e s14-machine-tables) (:e svex-env-boundp)
          (:e svex-lookup) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-released-post-busy-is-the-physical-successor-owner-field
  (implies (and (bitp rx) (s14-native-legal-control-statep prior))
    (equal (svex-env-lookup "chip/service/busy_Z" (s14-public-native-post prior 1 rx))
           (car (s14-fitted-public-mode (s14-public-native-high prior 1 rx)))))
  :hints (("Goal"
    :use ((:instance s14-fitted-post-busy-contact-equals-the-actual-successor-register
             (env (s14-public-native-base 1 rx prior)))
          (:instance s14-effect-real-post-contact-from-the-true-rising-clock
             (wire "chip/service/busy_Z") (rst 1))
          (:instance s14-public-new-field-is-the-physical-output
             (field '("busy" "busy_Z" 1)) (rst 1))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1)))
    :in-theory (union-theories '(s14-native-busy-clock-pair s14-fitted-public-mode
          s14-physical-owner-field s14-native-legal-control-statep s14-fitted-owner-inputs-known
          (:e s14-public-mode-location) (:e s14-public-finite-width-p)
          (:e s14-machine-tables) (:e svex-lookup) (:e bitp) (:e equal)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-busy-equation-evaluation-explicitly-names-the-sampled-bits
   (b* ((base (s14-public-native-base 1 rx prior))
        (old (s14-physical-owner-field :busy prior))
        (pre (s14-public-native-pre prior 1 rx))
        (permit (4vec-concat 1 (svex-env-lookup "chip/service/n216_7" pre) 0))
        (done (4vec-concat 1 (svex-env-lookup "chip/service/done_Z" pre) 0)))
     (equal (svex-eval (cadr (s14-native-busy-clock-pair :held)) base)
            (if (equal old 1) (4vec-? 1 (4vec-? permit (4vec-? done 0 1) 0) 0) 0)))
   :hints (("Goal"
     :use ((:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
              (wire "chip/service/n216_7") (rst 1))
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
              (wire "chip/service/done_Z") (rst 1)))
     :in-theory (union-theories '(s14-native-busy-clock-pair
          s14-effect-fit-selects-on-real-four-valued-equality
          s14-busy-evaluation-at-the-board-cut-samples-the-prior-register
          s14-busy-one-bit-expression-is-its-physical-width
          s14-busy-pin-and-select-have-their-four-valued-meaning
          svex-eval-of-quoted (:e 4vec-?) (:e 4vec-concat) (:e svex-kind)
          (:e svex-quote->val) (:e s14-machine-tables) (:e svex-lookup)
          (:e bitp) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-released-owned-busy-stays-set-exactly-without-clear-and-done
  (let* ((pre (s14-public-native-pre prior 1 rx))
         (permit (svex-env-lookup "chip/service/n216_7" pre))
         (done (svex-env-lookup "chip/service/done_Z" pre))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (equal (car (s14-fitted-public-mode prior)) 1)
                  (bitp permit) (implies (equal permit 1) (bitp done)))
      (equal (car (s14-fitted-public-mode next))
             (if (and (equal permit 1) (equal done 0)) 1 0))))
  :hints (("Goal"
    :cases ((equal (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior 1 rx)) 0)
            (equal (svex-env-lookup "chip/service/done_Z" (s14-public-native-pre prior 1 rx)) 0))
    :use ((:instance s14-owned-fitted-busy-register-releases-on-reset-clear-or-done
             (env (s14-public-native-base 1 rx prior)))
          s14-busy-equation-evaluation-explicitly-names-the-sampled-bits
          (:instance s14-public-new-field-is-the-physical-output
             (field '("busy" "busy_Z" 1)) (rst 1))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1)))
    :in-theory (union-theories '(s14-native-busy-clock-pair s14-fitted-public-mode
          s14-physical-owner-field s14-native-legal-control-statep s14-fitted-owner-inputs-known
          s14-effect-fit-selects-on-real-four-valued-equality
          s14-busy-evaluation-at-the-board-cut-samples-the-prior-register
          (:e s14-public-mode-location) (:e s14-public-finite-width-p)
          4vec-? 3vec-? bitp (:e 3vec-fix) (:e 4vec-fix) (:e 4vec->upper)
          (:e 4vec->lower) (:e 4vec-concat) (:e equal) car-cons cdr-cons
          svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
