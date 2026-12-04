(in-package "SV")

(include-book "native-intake-fetch-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-selected-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-intake-scratch-q-term (bank packed n)
  (if (zp n) 0
    (let ((bit (1- n)))
      (svex-call 'concat (list bit (s14-intake-scratch-q-term bank packed bit)
                             (s14-scratch-read-prior-q bank packed bit))))))

(defun s14-intake-response-term (bank)
  (if (assoc-eq bank *s14-physical-scalar-registers*)
      (s14-scalar-full-field bank t nil)
    (let ((row (assoc-eq bank acl2::*s14-scratch-layout*)))
      (s14-intake-scratch-q-term bank (caddr row) (cadddr row)))))

(local (defthmd s14-intake-fitted-variable-evaluation
  (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-intake-fitted-concat-evaluation
  (implies (natp w)
           (equal (svex-eval (svex-call 'concat (list w low high)) env)
                  (4vec-concat w (svex-eval low env) (svex-eval high env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-intake-fitted-rsh-evaluation
  (implies (natp w)
           (equal (svex-eval (svex-call 'rsh (list w word)) env)
                  (4vec-rsh w (svex-eval word env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthm s14-intake-packed-bit-index-is-natural
  (implies (and (posp packed) (natp bit))
           (natp (mod bit packed)))
  :hints (("Goal" :use ((:instance acl2::mod-type (x bit) (y packed))
                        (:instance acl2::integerp-mod (m bit) (n packed)))
           :in-theory (enable posp natp)))))

(local (defthmd s14-intake-scratch-bit-is-a-physical-response-digit
  (implies (and (natp bit) (posp packed))
           (equal (svex-eval (s14-scratch-read-prior-q bank packed bit) env)
                  (s14-scratch-registered-output-bit bank packed bit env)))
  :hints (("Goal"
           :in-theory (union-theories
                       '(s14-scratch-read-prior-q s14-scratch-physical-bit-term
                         s14-scratch-registered-output-bit s14-public-limit-term
                         s14-intake-fitted-variable-evaluation
                         s14-intake-fitted-concat-evaluation s14-intake-fitted-rsh-evaluation
                         s14-intake-packed-bit-index-is-natural svex-rewrite-top-correct
                         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) (:e natp))
                       (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s14-intake-scratch-q-term-is-the-physical-response
  (implies (posp packed)
           (equal (svex-eval (s14-intake-scratch-q-term bank packed n) env)
                  (s14-scratch-visible-word bank packed n nil 0 env)))
  :hints (("Goal"
           :induct (s14-intake-scratch-q-term bank packed n)
           :in-theory (union-theories
                       '(s14-intake-scratch-q-term s14-scratch-visible-word
                         s14-intake-scratch-bit-is-a-physical-response-digit
                         s14-intake-fitted-concat-evaluation svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
                         (:e equal) (:e natp) zp natp)
                       (theory 'minimal-theory))))))

(local (defthmd s14-intake-scalar-term-is-the-physical-response
  (equal (svex-eval (s14-scalar-full-field bank t nil) env)
         (s14-scalar-actual-word bank t env))
  :hints (("Goal"
           :in-theory (union-theories
                       '(s14-scalar-full-field s14-scalar-register-term
                         s14-public-previous-term s14-public-limit-term
                         s14-scalar-actual-word s14-scalar-native-part
                         s14-intake-fitted-concat-evaluation s14-intake-fitted-variable-evaluation
                         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) (:e not) (:type-prescription len) natp
                         car-cons cdr-cons)
                       (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s14-intake-scratch-layout-uses-positive-rows
  (implies (assoc-eq bank acl2::*s14-scratch-layout*)
           (posp (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  :hints (("Goal" :in-theory (union-theories
                             '(assoc-equal (:e cons) (:e car) (:e cdr) (:e equal) (:e posp))
                             (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-response-term-reads-real-q
  (implies (s14-intake-response-bank-p bank)
           (equal (svex-eval (s14-intake-response-term bank) env)
                  (s14-intake-read-response bank env)))
  :hints (("Goal"
           :in-theory (union-theories
                       '(s14-intake-response-bank-p s14-intake-response-term
                         s14-intake-read-response s14-intake-scalar-term-is-the-physical-response
                         s14-intake-scratch-q-term-is-the-physical-response
                         s14-intake-scratch-layout-uses-positive-rows)
                       (theory 'minimal-theory))
           :do-not-induct t)))

(defun s14-intake-ordinary-field (bank)
  (cadr (assoc-eq bank *s14-fast-source-map*)))

(defun s14-intake-static-q-alias-p (bank)
  (and (s14-intake-ordinary-field bank)
       (equal (svex-rewrite-top (s14-intake-response-term bank))
              (s14-arithmetic-source-word (s14-intake-ordinary-field bank)))))

(local (defthmd s14-intake-read-only-environment-prefix
  (equal (svex-env-lookup key (cons (cons name word) env))
         (if (and (svar-p name) (equal (svar-fix key) name))
             (4vec-fix word)
           (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local (defthmd s14-intake-no-masks
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
           :in-theory (enable svex-env-check-boolmasks)))))

(defun s14-intake-q-alias-event (bank)
  (declare (xargs :mode :program))
  (let* ((field (s14-intake-ordinary-field bank))
         (q (s14-intake-response-term bank))
         (arithmetic (s14-arithmetic-source-word field))
         (same (s14-intake-static-q-alias-p bank))
         (name (acl2::packn-pos (list 's14-intake-fitted-q- bank) 's14-intake-q-alias-event))
         (proof (if same nil (s14-public-proof-for-difference
                              (s14-public-bit-difference arithmetic q) nil))))
    `(local
      (defthmd ,name
        (equal (svex-eval (s14-arithmetic-source-word ,field)
                          (s14-public-native-base 1 rx prior))
               (s14-intake-read-response ,bank prior))
        :hints (("Goal"
                 :use (,`(:instance s14-intake-response-term-reads-real-q (bank ,bank) (env prior))
                       ,`(:instance svex-eval-when-envs-agree
                                    (x (s14-intake-response-term ,bank))
                                    (env1 (s14-public-native-base 1 rx prior)) (env2 prior))
                       ,(if same
                            `(:instance svex-rewrite-top-correct
                                        (x (s14-intake-response-term ,bank))
                                        (env (s14-public-native-base 1 rx prior)))
                          `(:instance s14-public-verified-outputs-agree
                                      (lhs (s14-arithmetic-source-word ,field))
                                      (rhs (s14-intake-response-term ,bank))
                                      (env (s14-public-native-base 1 rx prior))
                                      (masks nil) (proof ',proof))))
                 :in-theory (union-theories
                             '(svex-envs-agree s14-public-native-base s14-public-base-env
                               s14-intake-read-only-environment-prefix svex-env-lookup-of-append
                               s14-intake-no-masks (:e svar-boolmasks-p)
                               (:e svar-fix) (:e svar-p) (:e equal) (:e svex-vars)
                               (:e s14-machine-tables) (:e svex-env-boundp) (:e car)
                               (:e cdr) (:e endp) (:e s14-intake-response-bank-p)
                               (:e s14-intake-response-term) (:e svex-rewrite-top)
                               (:e s14-arithmetic-source-word) (:e s14-public-bit-difference)
                               (:e s14-snapshot-verified-proof) car-cons cdr-cons)
                             (theory 'minimal-theory))
                 :do-not '(preprocess)
                 :do-not-induct t))))))

(defun s14-intake-q-alias-events (banks)
  (declare (xargs :mode :program))
  (if (endp banks) nil
    (cons (s14-intake-q-alias-event (car banks))
          (s14-intake-q-alias-events (cdr banks)))))

(make-event (cons 'progn (s14-intake-q-alias-events *s14-effect-banks*)))

(defun s14-intake-q-alias-lemmas (banks)
  (if (endp banks) nil
    (cons (acl2::packn-pos (list 's14-intake-fitted-q- (car banks)) 's14-intake-q-alias-event)
          (s14-intake-q-alias-lemmas (cdr banks)))))

(make-event
 `(defthmd s14-intake-arithmetic-source-reads-the-ordinary-response-register
    (implies (member-eq bank *s14-effect-banks*)
             (equal (svex-eval (s14-arithmetic-source-word (s14-intake-ordinary-field bank))
                               (s14-public-native-base 1 rx prior))
                    (s14-intake-read-response bank prior)))
    :hints (("Goal"
             :in-theory (union-theories
                         '(member-equal s14-intake-ordinary-field assoc-equal car-cons cdr-cons
                           (:e equal) (:e endp) ,@(s14-intake-q-alias-lemmas *s14-effect-banks*))
                         (theory 'minimal-theory))
             :do-not-induct t))))

(local (defthmd s14-intake-lookup-of-fitted-operand-field
  (implies (and (svar-p field) (assoc-equal field fields))
           (equal (cdr (assoc-equal field (svex-alist-eval (s14-fast-binary-operand-subst fields) env)))
                  (svex-eval (s14-arithmetic-binary-word (cadr (assoc-equal field fields)) field) env)))
  :hints (("Goal" :induct (s14-fast-binary-operand-subst fields)
           :in-theory (e/d (s14-fast-binary-operand-subst svex-alist-eval assoc-equal)
                           (svex-eval s14-arithmetic-binary-word))))))

(local (defthmd s14-intake-packed-fields-are-valid-lookup-keys
  (let ((entry (assoc-equal field (s14-delivery-packed-field-layout))))
    (implies entry (and (svar-p field) (natp (cadr entry)))))
  :hints (("Goal"
           :in-theory (union-theories '(s14-delivery-packed-field-layout assoc-equal
                                       (:e svar-p) (:e natp) (:e equal) (:e endp)
                                       (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-packed-source-field-is-the-fitted-contact
  (let* ((row (assoc-equal field (s14-delivery-packed-field-layout)))
         (width (cadr row)))
    (implies row
             (equal (s14-fast-source-word field (s14-fast-age-two-payload env))
                    (loghead width (ifix (svex-eval (s14-arithmetic-source-word field) env))))))
  :hints (("Goal"
           :use (s14-intake-packed-fields-are-valid-lookup-keys
                 (:instance s14-native-fast-word-at-every-recorded-field-position
                            (name field) (values (svex-alist-eval (s14-fast-fitted-operands) env)))
                 (:instance s14-intake-lookup-of-fitted-operand-field
                            (fields (s14-delivery-packed-field-layout)))
                 (:instance s14-arithmetic-eval-binary-word
                            (width (cadr (assoc-equal field (s14-delivery-packed-field-layout))))))
           :in-theory (e/d (s14-fast-age-two-payload s14-fast-fitted-operands
                           s14-delivery-packed-field-layout bitops::loghead-of-loghead-2)
                           (s14-fast-binary-operand-subst s14-fast-source-word
                            s14-arithmetic-source-word s14-delivery-pack svex-alist-eval
                            svex-eval loghead))
           :do-not-induct t)))
