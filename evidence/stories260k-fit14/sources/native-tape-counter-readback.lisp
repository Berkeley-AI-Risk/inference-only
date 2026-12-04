(in-package "SV")
(include-book "native-tape-counter-actual" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-small-physical-word-is-its-four-valued-slice
   (implies (member-equal width '(1 7 8))
     (equal (svex-eval (s14-public-limit-term width expr) env)
            (4vec-concat width (svex-eval expr env) 0)))
   :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply)
                                    (4vec-concat))))))

(local
 (defthmd s14-physical-counter-concat-and-select-are-their-svex-values
   (and (equal (svex-eval (svex-call '? (list test on off)) env)
               (4vec-? (svex-eval test env) (svex-eval on env) (svex-eval off env)))
        (equal (svex-eval (svex-call '+ (list a 1)) env)
               (4vec-plus (svex-eval a env) 1))
        (equal (svex-eval (svex-var name) env) (svex-env-lookup name env)))
   :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply)
                              (4vec-plus 4vec-? svex-env-lookup))))))

(local
 (defthmd s14-tape-count-expected-words-read-the-fitted-operand-terms
   (let* ((n (svex-eval (s14-public-control-word '("length" "length" 8) :old) base))
          (c (svex-eval (s14-public-control-word '("cached" "cached" 7) :old) base))
          (rst (4vec-concat 1 (svex-env-lookup "service_rst_n" base) 0))
          (permit (4vec-concat 1 (svex-eval (s14-public-pre-contact "chip/service/n216_7") base) 0))
          (writep (4vec-concat 1 (svex-eval (s14-public-pre-contact "chip/service/n135_3") base) 0))
          (done (4vec-concat 1 (svex-eval (s14-public-pre-contact "chip/service/done_Z") base) 0)))
     (and (equal (svex-eval (s14-tape-counter-expected :length) base)
                 (4vec-concat 8 (4vec-? rst (4vec-? permit (4vec-? writep (4vec-plus n 1) n) 0) 0) 0))
          (equal (svex-eval (s14-tape-counter-expected :cached) base)
                 (4vec-concat 7 (4vec-? rst (4vec-? permit (4vec-? done n c) 0) 0) 0))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-tape-counter-expected s14-small-physical-word-is-its-four-valued-slice
              s14-physical-counter-concat-and-select-are-their-svex-values
              svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) (:e member-equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-counter-base-preserves-clock-lookups
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
     (equal (svex-env-lookup key
                            (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) tail))
            (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local
 (defthmd s14-counter-reset-is-left-of-the-parameter-environment
   (implies (bitp rst)
     (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
   :hints (("Goal" :in-theory (enable bitp s14-public-base-env svex-env-lookup)
                    :do-not-induct t))))

(local
 (defthmd s14-tape-counter-base-reset-is-the-sampled-bit
   (implies (bitp rst)
     (equal (4vec-concat 1 (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) 0)
            rst))
   :hints (("Goal" :cases ((equal rst 0))
     :use ((:instance s14-counter-reset-is-left-of-the-parameter-environment
              (params (cadddr (s14-machine-tables)))))
     :in-theory (union-theories '(s14-public-native-base bitp (:e 4vec-concat))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-count-field-is-the-exact-slice-of-its-delay-register
   (implies (or (equal which :length) (equal which :cached))
     (equal (s14-physical-owner-field which env)
            (if (equal which :length)
                (4vec-concat 8 (svex-env-lookup (s14-public-register-key "length") env) 0)
              (4vec-concat 7 (svex-env-lookup (s14-public-register-key "cached") env) 0))))
   :hints (("Goal" :cases ((equal which :length))
     :in-theory (e/d (s14-physical-owner-field (:e s14-public-mode-location)
                      svex-eval svexlist-eval svex-apply)
                     (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(local
 (defthmd s14-count-old-field-survives-the-injected-board-parameters
   (implies (or (equal which :length) (equal which :cached))
     (equal (s14-physical-owner-field which (s14-public-native-base rst rx prior))
            (s14-physical-owner-field which prior)))
   :hints (("Goal" :cases ((equal which :length))
     :use ((:instance s14-count-field-is-the-exact-slice-of-its-delay-register
              (env (s14-public-native-base rst rx prior)))
           (:instance s14-count-field-is-the-exact-slice-of-its-delay-register (env prior)))
     :in-theory (union-theories '(s14-public-native-base s14-public-base-env
                svex-env-lookup-of-append s14-counter-base-preserves-clock-lookups
                (:e s14-public-register-key) (:e svar-p)
                (:e s14-machine-tables) (:e svex-env-boundp) (:e svex-lookup) (:e svar-fix)
                (:e car) (:e cdr) car-cons cdr-cons (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-tape-counters-advance-from-the-actual-sampled-controls
  (let* ((pre (s14-public-native-pre prior rst rx))
         (next (s14-public-native-high prior rst rx))
         (n (s14-physical-owner-field :length prior))
         (c (s14-physical-owner-field :cached prior))
         (permit (4vec-concat 1 (svex-env-lookup "chip/service/n216_7" pre) 0))
         (writep (4vec-concat 1 (svex-env-lookup "chip/service/n135_3" pre) 0))
         (done (4vec-concat 1 (svex-env-lookup "chip/service/done_Z" pre) 0)))
    (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior))
      (and (equal (s14-physical-owner-field :length next)
                  (4vec-concat 8 (4vec-? rst (4vec-? permit (4vec-? writep (4vec-plus n 1) n) 0) 0) 0))
           (equal (s14-physical-owner-field :cached next)
                  (4vec-concat 7 (4vec-? rst (4vec-? permit (4vec-? done n c) 0) 0) 0)))))
  :hints (("Goal"
    :use ((:instance s14-tape-count-expected-words-read-the-fitted-operand-terms
             (base (s14-public-native-base rst rx prior)))
          (:instance s14-actual-tape-length-equation-follows-the-physical-write-and-clear
             (env (s14-public-native-base rst rx prior)))
          (:instance s14-actual-raw-cache-equation-follows-the-physical-done-and-clear
             (env (s14-public-native-base rst rx prior)))
          (:instance s14-public-new-field-is-the-physical-output (field '("length" "length" 8)))
          (:instance s14-public-new-field-is-the-physical-output (field '("cached" "cached" 7)))
          (:instance s14-count-old-field-survives-the-injected-board-parameters (which :length))
          (:instance s14-count-old-field-survives-the-injected-board-parameters (which :cached))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
             (wire "chip/service/n216_7"))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
             (wire "chip/service/n135_3"))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
             (wire "chip/service/done_Z"))
          s14-tape-counter-base-reset-is-the-sampled-bit
          s14-typed-native-control-registers-supply-every-owner-input-mask)
    :in-theory (union-theories '(s14-tape-counter-risen s14-physical-owner-field
                s14-native-legal-control-statep s14-fitted-owner-inputs-known
                (:e s14-public-mode-location) (:e s14-public-finite-width-p)
                (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr)
                (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
             (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
