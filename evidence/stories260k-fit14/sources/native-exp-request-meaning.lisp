(in-package "SV")
(include-book "native-exp-request-equations" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-comparison-for-fitted-exp-index-widths
 (implies (and (4vec-p val) (member-equal w '(1 12)))
 (iff (equal (4vec-bitand (4vec-bitnot (4vec-< val 0)) (4vec-< val (expt 2 w))) -1)
      (unsigned-byte-p w val)))
 :hints (("Goal" :cases ((integerp val)) :in-theory (enable 4vec-< 4vec-p 4vec->upper 4vec->lower
     2vec->val 2vec-p bool->vec 4vec-bitand 4vec-bitnot 3vec-bitnot 3vec-bitand
     unsigned-byte-p integer-range-p member-equal) :do-not-induct t))))
(defthmd s14-exp-symbolic-unsigned-check-is-the-endpoint-or-index-type
 (implies (member-equal w '(1 12))
  (iff (equal (svex-eval (s14-public-unsigned-check w term) env) -1)
       (unsigned-byte-p w (svex-eval term env))))
 :hints (("Goal" :use ((:instance s14-comparison-for-fitted-exp-index-widths (val (svex-eval term env))))
     :in-theory (e/d (s14-public-unsigned-check svex-eval svexlist-eval svex-apply)
                 (4vec-< 4vec-bitand 4vec-bitnot)) :do-not-induct t)))

(local
 (defthmd s14-exp-route-case-equality-eval
  (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                         svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-route-on-bits-computes-the-ordinary-and
  (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
    (equal (svex-eval (svex-call 'bitand (list a b)) env)
           (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))

(local
 (defthmd s14-exp-route-on-a-bit-computes-the-ordinary-select
  (implies (bitp (svex-eval flag env))
    (equal (svex-eval (svex-call '? (list flag yes no)) env)
           (if (equal (svex-eval flag env) 1) (svex-eval yes env) (svex-eval no env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))

(local
 (defthmd s14-exp-raw-capture-condition-is-a-bit-in-any-sampled-state
  (bitp (svex-eval (s14-exp-native-lane-transfer-enabled lane) env))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-native-lane-transfer-enabled m5d-vg-all
             s14-exp-route-case-equality-eval s14-exp-route-on-bits-computes-the-ordinary-and
             bitp (:e bitp) (:e endp) (:e car) (:e cdr) car-cons cdr-cons
             svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun s14-exp-qualified-route-template (endpoint address capture)
  (m5d-vg-all
    (list (m5d-vg-test '=== (s14-public-unsigned-check 1 endpoint) -1)
          (m5d-vg-imp (m5d-vg-test '=== endpoint 0)
            (m5d-vg-all
             (list capture
                   (m5d-vg-test '=== (s14-public-unsigned-check 12 address) -1)))))))

(local
 (defthmd s14-exp-qualified-route-template-means-endpoint-or-width-and-capture
  (implies (and (bitp (svex-eval capture env))
                (equal (svex-eval (s14-exp-qualified-route-template endpoint address capture) env) 1))
    (and (bitp (svex-eval endpoint env))
         (implies (equal (svex-eval endpoint env) 0)
           (and (unsigned-byte-p 12 (svex-eval address env))
                (equal (svex-eval capture env) 1)))))
  :hints (("Goal"
    :use ((:instance s14-exp-symbolic-unsigned-check-is-the-endpoint-or-index-type (w 1) (term endpoint))
          (:instance s14-exp-symbolic-unsigned-check-is-the-endpoint-or-index-type (w 12) (term address)))
    :in-theory (union-theories '(s14-exp-qualified-route-template m5d-vg-all m5d-vg-imp
              s14-exp-route-case-equality-eval s14-exp-route-on-bits-computes-the-ordinary-and
              s14-exp-route-on-a-bit-computes-the-ordinary-select
              bitp unsigned-byte-p integer-range-p (:e bitp) (:e expt) (:e nfix) (:e natp)
              (:e endp) (:e car) (:e cdr) (:e <) (:e member-equal) car-cons cdr-cons
              svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-a-real-raised-exp-request-supplies-its-endpoint-or-typed-physical-macro-route
  (let* ((env (s14-public-native-base rst rx prior))
         (row '("exponential-endpoint" ("core" . "endpoint_select_q") 1))
         (endpoint (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx)))
         (captured (svex-eval (s14-exp-native-lane-transfer-enabled lane)
                             (s14-exp-native-rise-expression-env prior rst rx)))
         (addr (s14-exp-native-sampled-address prior rst rx)))
    (implies (and (natp lane) (< lane 8) (bitp rst) (bitp rx)
                  (svex-env-boolmasks-ok env *s14-exp-fitted-index-type-masks*)
                  (equal (svex-eval (s14-exp-native-next-request) env) 1))
      (and (bitp endpoint)
           (implies (equal endpoint 0) (and (unsigned-byte-p 12 addr) (equal captured 1))))))
 :hints (("Goal"
   :use ((:instance s14-qualified-exponential-request-establishes-defined-endpoint-and-every-required-capture
                 (env (s14-public-native-base rst rx prior)))
         (:instance s14-exp-qualified-route-template-means-endpoint-or-width-and-capture
                 (endpoint (s14-public-risen-term '("exponential-endpoint" ("core" . "endpoint_select_q") 1)))
                 (address (s14-exp-fitted-address-on-the-physical-setup-half-clock))
                 (capture (s14-exp-fitted-input-capture-term lane)) (env (s14-public-native-base rst rx prior)))
         (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor
                 (row '("exponential-endpoint" ("core" . "endpoint_select_q") 1)))
         (:instance s14-exp-raw-capture-condition-is-a-bit-in-any-sampled-state
                 (env (s14-exp-native-rise-expression-env prior rst rx)))
         s14-the-exp-capture-equation-is-the-actual-two-half-clock-capture-condition
         s14-the-exp-lookup-address-is-the-address-on-the-real-low-half-clock)
   :in-theory (union-theories '(s14-exp-qualified-route-template s14-exp-fitted-binary-response-route
                  car-cons cdr-cons (:e member-equal))
             (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
