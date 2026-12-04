(in-package "SV")

(include-book "native-fetch-exp-observer-cones" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-fetch-exp-operand-bits (prior rx)
  (svex-eval (s14-fetch-exp-operand-term) (s14-public-native-base 1 rx prior)))

(defund s14-fetch-exp-qualified-request-p (prior rx)
  (let ((base (s14-public-native-base 1 rx prior)))
    (and (bitp rx)
         (s14-native-legal-control-statep prior)
         (s14-native-non-exp-cursor-status-state-known prior)
         (unsigned-byte-p 64 (s14-fetch-exp-operand-bits prior rx))
         (svex-env-boolmasks-ok base *s14-exp-operand-prior-masks*)
         (equal (svex-eval (s14-exp-native-next-request) base) 1))))

(local
 (defthmd s14-fetch-exp-signed-term-eval
   (implies (integerp (svex-eval a env))
     (equal (svex-eval (svex-call 'signx (list 64 a)) env)
            (logext 64 (svex-eval a env))))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext
        4vec-fix 4vec-p 4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(local
 (defthmd s14-fetch-exp-truncate-term-eval
   (implies (integerp (svex-eval a env))
     (equal (svex-eval (s14-public-limit-term 12 a) env)
            (loghead 12 (svex-eval a env))))
   :hints (("Goal"
     :use ((:instance s14-fetch-low-cut-evaluates (term a) (width 12)))
     :in-theory (e/d (4vec-concat 4vec->upper 4vec->lower 4vec bitops::logapp-of-j-0)
                     (s14-public-limit-term svex-eval loghead))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-exp-low-slice-of-positive-operand
   (implies (and (integerp a) (<= 0 (logext 64 a)) (< (logext 64 a) 4096))
     (equal (loghead 12 a) (logext 64 a)))
   :hints (("Goal"
     :use ((:instance bitops::cancel-logext-under-loghead (m 12) (n 64) (x a))
           (:instance acl2::loghead-identity (size 12) (i (logext 64 a))))
     :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthmd s14-fetch-exp-clamp-terms-eval
  (let* ((env (s14-public-native-base 1 rx prior))
         (a (s14-fetch-exp-operand-bits prior rx))
         (at (s14-exp-index-of a)))
    (implies (unsigned-byte-p 64 a)
      (and (equal (svex-eval (s14-fetch-exp-below-endpoint-term) env)
                  (if (equal at 4096) 0 1))
           (implies (< at 4096)
             (equal (svex-eval (s14-fetch-exp-canonical-low-index-term) env) at)))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-fetch-exp-below-endpoint-term s14-fetch-exp-canonical-low-index-term
                  s14-fetch-exp-signed-operand-term s14-fetch-exp-operand-bits
                  s14-fetch-exp-signed-term-eval s14-fetch-exp-truncate-term-eval
                  s14-fetch-exp-low-slice-of-positive-operand
                  s14-event-routed-vg-less s14-event-routed-eval-int
                  s14-effect-fit-selects-on-real-four-valued-equality
                  s14-exp-index-of min max unsigned-byte-p integer-range-p
                  (:type-prescription logext) (:e expt) (:e equal) (:e <))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-exp-miter-term-values
   (let* ((env (s14-public-native-base 1 rx prior))
          (at (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)))
          (endpoint (if (equal at 4096) 1 0)))
      (implies (s14-fetch-exp-qualified-request-p prior rx)
        (and (equal (svex-eval (s14-fetch-exp-enable-term nil) env) (- 1 endpoint))
             (equal (svex-eval (s14-fetch-exp-enable-term t) env) endpoint)
             (equal (svex-eval (s14-public-risen-term *s14-native-exp-endpoint-row*) env)
                    endpoint)
             (implies (< at 4096)
               (and (equal (svex-eval (s14-fetch-exp-observer-index-term) env) at)
                    (equal (svex-eval (s14-exp-fitted-address-on-the-physical-setup-half-clock)
                                      env) at))))))
   :hints (("Goal"
     :use (s14-fetch-exp-clamp-terms-eval
           (:instance s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms (n 0))
           (:instance s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms (n 1))
           (:instance s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms (n 2))
           (:instance s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms (n 3))
           (:instance s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms (n 5))
           (:instance s14-exp-index-bounds (a (s14-fetch-exp-operand-bits prior rx)))
           (:instance s14-event-routed-conjoin-selected-bit
            (env (s14-public-native-base 1 rx prior))
            (a (s14-exp-native-next-request)) (b (svex-call 'bitand (list (s14-fetch-exp-below-endpoint-term) 1))))
           (:instance s14-event-routed-conjoin-selected-bit
            (env (s14-public-native-base 1 rx prior))
            (a (s14-fetch-exp-below-endpoint-term)) (b 1)))
     :in-theory (union-theories '(s14-fetch-exp-qualified-request-p s14-fetch-exp-observer-terms
           s14-fetch-exp-observer-masks m5d-vg-all s14-effect-fit-selects-on-real-four-valued-equality
           s14-event-routed-eval-int svex-eval-of-quoted
           (:e svex-kind) (:e svex-quote->val) (:e equal) (:e <) (:e unary--) (:e binary-+)
           (:e natp) natp car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-exp-sampled-address-and-endpoint
  (let* ((at (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)))
         (high (s14-public-native-high prior 1 rx)))
    (implies (s14-fetch-exp-qualified-request-p prior rx)
      (and (equal (svex-eval (s14-public-previous-term *s14-native-exp-endpoint-row*) high)
                  (if (equal at 4096) 1 0))
           (implies (< at 4096)
             (and (equal (s14-exp-native-sampled-address prior 1 rx) at)
                  (unsigned-byte-p 12 at))))))
  :hints (("Goal"
    :use (s14-fetch-exp-miter-term-values
          (:instance s14-the-exp-lookup-address-is-the-address-on-the-real-low-half-clock (rst 1))
          (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor
                     (row *s14-native-exp-endpoint-row*) (rst 1))
          (:instance s14-exp-index-bounds (a (s14-fetch-exp-operand-bits prior rx))))
    :in-theory (union-theories '(s14-fetch-exp-qualified-request-p (:e bitp)
                (:e s14-public-risen-term) (:e member-equal) (:e cdr) (:e car)
                s14-event-routed-eval-int unsigned-byte-p integer-range-p
                (:e expt) (:e equal) car-cons cdr-cons)
             (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-exp-registered-low-response
  (let* ((at (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)))
         (high (s14-public-native-high prior 1 rx))
         (word (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) high)))
    (implies (and (s14-fetch-exp-qualified-request-p prior rx) (< at 4096))
      (and (equal word (nth at (exp-words))) (unsigned-byte-p 31 word))))
  :hints (("Goal"
    :use (s14-fetch-exp-sampled-address-and-endpoint
          (:instance s14-real-operand-typed-nonendpoint-request-enables-every-lookup-lane
                     (lane 0) (n 8) (rst 1))
          (:instance s14-real-31-bit-exponential-response-equals-the-authentic-table-word (rst 1)))
    :in-theory (union-theories '(s14-fetch-exp-qualified-request-p (:e natp) (:e <)
             (:e binary-+) (:e bitp) (:e equal) (:e expt) posp unsigned-byte-p integer-range-p)
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
