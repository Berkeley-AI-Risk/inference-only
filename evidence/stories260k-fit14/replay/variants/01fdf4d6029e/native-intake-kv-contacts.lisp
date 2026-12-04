; Join the packed arithmetic field names to the actual K/V primitive outputs.
(in-package "SV")

(include-book "native-intake-ordinary-q" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-schedule" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-intake-kv-fields (v)
  (if v '("vc-selected" "vc0" "vc1") '("kc-selected" "kc0" "kc1")))

(local
 (defthmd s14-intake-kv-no-masks
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
            :in-theory (enable svex-env-check-boolmasks)))))

(local
 (defund s14-intake-kv-delayed-term (v field)
   (if (equal field 0)
       (s14-public-previous-term (list nil (m5d-kv-selector-name v) 1))
     (m5d-rkv-word v (if (equal field 1) 0 1) 16))))

(local
 (defun s14-intake-kv-contact-proof (v field name)
   (declare (xargs :mode :program))
   (let* ((lhs (s14-arithmetic-source-word (nth field (s14-intake-kv-fields v))))
          (rhs (s14-intake-kv-delayed-term v field))
          (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
     `(defthmd ,name
        (equal (svex-eval (s14-arithmetic-source-word
                            (nth ,field (s14-intake-kv-fields ,v))) env)
               (svex-eval (s14-intake-kv-delayed-term ,v ,field) env))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (s14-arithmetic-source-word
                                         (nth ,field (s14-intake-kv-fields ,v))))
                                  (rhs (s14-intake-kv-delayed-term ,v ,field))
                                  (proof ',proof) (masks nil)))
                 :in-theory (union-theories
                             '(s14-intake-kv-no-masks
                               (:e s14-intake-kv-fields) (:e nth)
                               (:e s14-arithmetic-source-word)
                               (:e s14-intake-kv-delayed-term)
                               (:e s14-public-bit-difference) (:e svar-boolmasks-p)
                               (:e s14-snapshot-verified-proof))
                             (theory 'minimal-theory))
                 :do-not '(preprocess) :do-not-induct t))))))

(local (make-event (value (s14-intake-kv-contact-proof nil 0 's14-intake-k-selector-contact))))
(local (make-event (value (s14-intake-kv-contact-proof nil 1 's14-intake-k-low-contact))))
(local (make-event (value (s14-intake-kv-contact-proof nil 2 's14-intake-k-high-contact))))
(local (make-event (value (s14-intake-kv-contact-proof t 0 's14-intake-v-selector-contact))))
(local (make-event (value (s14-intake-kv-contact-proof t 1 's14-intake-v-low-contact))))
(local (make-event (value (s14-intake-kv-contact-proof t 2 's14-intake-v-high-contact))))

(local
 (defthmd s14-intake-kv-read-delayed-bit
   (equal (svex-eval (s14-public-limit-term 1 (svex-var (s14-public-register-key name)))
                     (s14-public-native-base 1 rx prior))
          (4vec-concat 1 (svex-env-lookup (s14-public-register-key name) prior) 0))
   :hints (("Goal"
            :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply
                            m5d-kv-raw-previous-state-is-the-actual-delayed-register)
                           (s14-public-native-base s14-machine-tables s14-public-register-key
                            svex-env-lookup 4vec-concat))))))

(local
 (defthmd s14-intake-kv-svex-concat
   (implies (natp w)
     (equal (svex-eval (svex-call 'concat (list w a b)) env)
            (4vec-concat w (svex-eval a env) (svex-eval b env))))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     svex-kind svex-quote->val)))))

(local
 (defthmd s14-intake-kv-read-delayed-word
   (equal (svex-eval (m5d-rkv-word v bank n) (s14-public-native-base 1 rx prior))
          (m5d-rkv-register-word v bank n prior))
   :hints (("Goal" :induct (m5d-rkv-word v bank n)
            :in-theory (e/d (m5d-rkv-word m5d-rkv-register-word m5d-kv-raw-response-bit
                            m5d-kv-q-old s14-intake-kv-read-delayed-bit
                            s14-intake-kv-svex-concat)
                           (m5d-kv-s14-path s14-public-native-base s14-public-register-key
                            s14-public-limit-term 4vec-concat svex-var svex-eval svex-call
                            svex-env-lookup))))))

(defthmd s14-intake-kv-source-contacts-read-the-delayed-selector-and-words
  (b* (((list selector low high) (s14-intake-kv-fields v))
       (env (s14-public-native-base 1 rx prior)))
    (implies (booleanp v)
      (and (equal (svex-eval (s14-arithmetic-source-word selector) env)
                  (m5d-rkv-selector v prior))
           (equal (svex-eval (s14-arithmetic-source-word low) env)
                  (m5d-rkv-register-word v 0 16 prior))
           (equal (svex-eval (s14-arithmetic-source-word high) env)
                  (m5d-rkv-register-word v 1 16 prior)))))
  :hints (("Goal" :cases ((equal v t))
           :use ((:instance s14-intake-k-selector-contact (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-k-low-contact (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-k-high-contact (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-v-selector-contact (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-v-low-contact (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-v-high-contact (env (s14-public-native-base 1 rx prior))))
           :in-theory (union-theories
                       '(booleanp s14-intake-kv-fields s14-intake-kv-delayed-term
                         s14-intake-kv-read-delayed-word s14-intake-kv-read-delayed-bit
                         s14-public-previous-term m5d-rkv-selector car-cons cdr-cons
                         (:e equal) (:e nth) (:e m5d-kv-selector-name))
                       (theory 'minimal-theory))
           :do-not-induct t)))

(local
 (defthmd s14-intake-kv-packed-field-layout
   (b* (((list selector low high) (s14-intake-kv-fields v))
        (fields (s14-delivery-packed-field-layout)))
     (and (equal (cadr (assoc-equal selector fields)) 1)
          (equal (cadr (assoc-equal low fields)) 16)
          (equal (cadr (assoc-equal high fields)) 16)))
   :hints (("Goal" :cases (v)
            :in-theory (union-theories '(s14-intake-kv-fields car-cons cdr-cons
                                         (:e s14-delivery-packed-field-layout) (:e assoc-equal))
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-intake-kv-packed-role-uses-its-selected-field
   (b* (((list selector low high) (s14-intake-kv-fields v)))
     (equal (s14-fast-role-value (if v :vc :kc) payload)
            (logext 16 (s14-fast-source-word
                         (if (equal (s14-fast-source-word selector payload) 1) high low)
                         payload))))
   :hints (("Goal" :cases (v)
            :in-theory (union-theories '(s14-fast-role-value s14-intake-kv-fields
                                         (:e s14-role-name) (:e assoc-equal) (:e equal)
                                         car-cons cdr-cons eql)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-intake-kv-known-selected-word-supplies-the-packed-role
  (b* ((bank (m5d-rkv-selector v prior))
       (word (m5d-rkv-register-word v bank 16 prior))
       (role (if v :vc :kc))
       (env (s14-public-native-base 1 rx prior)))
    (implies (and (booleanp v) (bitp bank) (integerp word))
      (and (equal (svex-eval (s14-fast-source-ready role) env) 1)
           (equal (s14-fast-role-value role (s14-fast-age-two-payload env))
                  (logext 16 word)))))
  :hints (("Goal" :cases ((equal v t) (equal (m5d-rkv-selector v prior) 1))
           :use (s14-intake-kv-source-contacts-read-the-delayed-selector-and-words
                 s14-intake-kv-packed-field-layout
                 (:instance s14-intake-kv-packed-role-uses-its-selected-field
                            (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))
                 (:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field (nth 0 (s14-intake-kv-fields v)))
                            (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field (nth 1 (s14-intake-kv-fields v)))
                            (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field (nth 2 (s14-intake-kv-fields v)))
                            (env (s14-public-native-base 1 rx prior))))
           :in-theory (union-theories
                       '(booleanp bitp s14-fast-source-ready s14-intake-kv-fields
                         s14-arithmetic-bank-ready s14-arithmetic-eval-case-select
                         s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word
                         (:e s14-role-name) (:e assoc-equal) (:e equal) (:e integerp)
                         (:e loghead) (:e nth) (:e posp) (:e nfix) (:e <) (:e binary-+) ifix car-cons cdr-cons
                         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
                         bitops::cancel-loghead-under-logext)
                       (theory 'minimal-theory))
           :do-not-induct t)))
