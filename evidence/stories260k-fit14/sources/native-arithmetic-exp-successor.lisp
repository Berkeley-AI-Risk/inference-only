(in-package "SV")

(include-book "native-arithmetic-status-successor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-operand-safety" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-constant-status" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-reset-safety" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-arithmetic-exp-successor-masks*
  (s14-public-width-masks
    '((nil ("core" . "exp_valid") 1)
      (nil ("core" . "exp_range") 1)
      (nil ("core" "exponential" . "VCC") 1)
      (nil ("core" . "endpoint_select_q") 1))))

(assert-event
 (and (equal (len *s14-arithmetic-exp-successor-masks*) 4)
      (equal (len *s14-cursor-status-without-raw-exp-masks*) 23)
      (equal (len *s14-cursor-status-after-iterative-and-raw-exp-masks*) 8)
      (s14-exp-mask-rows-covered-p *s14-cursor-status-after-iterative-and-raw-exp-masks*
        (append *s14-arithmetic-service-successor-masks* *s14-arithmetic-exp-successor-masks*))))

(local
 (defthmd s14-arithmetic-exp-projection-has-the-real-register-low-bit
   (equal (svex-eval (s14-public-previous-term (list label path 1)) state)
          (4vec-concat 1 (svex-env-lookup (s14-public-register-key path) state) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-public-previous-term s14-public-limit-term svex-eval
                      svex-env-fastlookup svexlist-eval svex-apply)
                     (4vec-concat))))))

(local
 (defthmd s14-arithmetic-exp-limited-integer-types-the-register-bit
   (implies (integerp (4vec-concat 1 word 0))
     (4vec-boolmaskp word 1))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                     bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                     bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
                    (logmask))))))

(local
 (defund s14-arithmetic-exp-unrequested-test ()
   (m5d-vg-test '=== (s14-exp-native-next-request) 0)))

(local
 (defund s14-arithmetic-exp-endpoint-type-test ()
   (s14-public-unsigned-check 1 (s14-public-risen-term *s14-native-exp-endpoint-row*))))

(local
 (defthmd s14-arithmetic-exp-case-comparison-is-two-valued
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal"
     :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                        svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

; Unselected A is four-valued on this clock. Check only the held/qualified
; endpoint bit under the actual inactive request condition.
(make-event
 (b* ((guard (s14-arithmetic-exp-unrequested-test))
      (actual (s14-arithmetic-exp-endpoint-type-test))
      (proof (s14-snapshot-checked-region-certificate
               (s14-slow-direct-error guard actual -1) *s14-native-cursor-small-mask*)))
   (value
    `(local
      (defthmd s14-checked-inactive-exp-guard-leaves-the-actual-endpoint-bit-defined
        (let ((base (s14-public-native-base rst rx prior)))
          (implies (and (bitp rst) (bitp rx)
                        (s14-native-cursor-small-mask-known base)
                        (equal (svex-eval (s14-arithmetic-exp-unrequested-test) base) 1))
            (bitp (svex-eval (s14-public-previous-term *s14-native-exp-endpoint-row*)
                              (s14-public-native-high prior rst rx)))))
        :hints (("Goal"
          :use ((:instance s14-native-verified-live-clock-word-agreement
                   (guard (s14-arithmetic-exp-unrequested-test))
                   (actual (s14-arithmetic-exp-endpoint-type-test)) (expected -1)
                   (bools *s14-native-cursor-small-mask*) (proof ',proof)
                   (env (s14-public-native-base rst rx prior)))
                (:instance s14-exp-symbolic-unsigned-check-is-the-endpoint-or-index-type
                   (w 1) (term (s14-public-risen-term *s14-native-exp-endpoint-row*))
                   (env (s14-public-native-base rst rx prior)))
                (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor
                   (row *s14-native-exp-endpoint-row*)))
          :in-theory (union-theories '(s14-native-cursor-small-mask-known bitp unsigned-byte-p
             integer-range-p (:e expt) (:e s14-arithmetic-exp-unrequested-test)
             (:e s14-arithmetic-exp-endpoint-type-test) (:e s14-public-risen-term)
             (:e s14-public-unsigned-check)
             (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
             (:e member-equal) (:e equal) (:e svex-kind) (:e svex-quote->val)
             svex-eval-of-quoted)
            (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))))))

(local
 (defthmd s14-no-exp-request-leaves-the-actual-endpoint-bit-defined
   (let ((base (s14-public-native-base rst rx prior)))
     (implies (and (bitp rst) (bitp rx)
                   (s14-native-cursor-small-mask-known base)
                   (equal (svex-eval (s14-exp-native-next-request) base) 0))
       (bitp (svex-eval (s14-public-previous-term *s14-native-exp-endpoint-row*)
                        (s14-public-native-high prior rst rx)))))
   :hints (("Goal"
     :use (s14-checked-inactive-exp-guard-leaves-the-actual-endpoint-bit-defined)
     :in-theory (union-theories '(s14-arithmetic-exp-unrequested-test
         s14-arithmetic-exp-case-comparison-is-two-valued
         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-a-defined-selected-exp-operand-types-the-real-request-endpoint
   (let ((base (s14-public-native-base rst rx prior)))
     (implies (and (bitp rst) (bitp rx)
                   (s14-native-legal-control-statep prior)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (integerp (s14-scalar-actual-word :a t prior))
                   (equal (svex-eval (s14-exp-native-next-request) base) 1))
       (bitp (svex-eval (s14-public-previous-term *s14-native-exp-endpoint-row*)
                        (s14-public-native-high prior rst rx)))))
   :hints (("Goal"
     :use (s14-physical-exp-request-needs-only-a-defined-selected-operand-and-old-controls
           (:instance s14-real-exp-request-is-typed-when-the-actual-fetched-operand-is-known
                      (lane 0)))
     :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-range-flag-is-the-physical-register-slice
   (equal (svex-eval (m5d-vg-status-bit "exp_range") state)
          (4vec-concat 1
            (svex-env-lookup (s14-public-register-key '("core" . "exp_range")) state) 0))
   :hints (("Goal"
     :in-theory (e/d (m5d-vg-status-bit s14-public-previous-term s14-public-limit-term
                      svex-eval svex-env-fastlookup svexlist-eval svex-apply)
                     (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(local
 (defthmd s14-four-fit14-exp-rows-are-known-after-the-released-edge
   (let* ((base (s14-public-native-base 1 rx prior))
          (next (s14-public-native-high prior 1 rx))
          (request (svex-eval (s14-exp-native-next-request) base)))
     (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                   (s14-native-cursor-status-state-known prior)
                   (s14-exp-physical-response-range-safe prior)
                   (implies (equal request 1) (integerp (s14-scalar-actual-word :a t prior))))
       (and (s14-exp-physical-response-range-safe next)
            (svex-env-check-boolmasks *s14-arithmetic-exp-successor-masks* next))))
   :hints (("Goal"
     :cases ((equal (svex-eval (s14-exp-native-next-request)
                               (s14-public-native-base 1 rx prior)) 1))
     :use (s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
           (:instance s14-running-cursor-mask-follows-from-native-control-and-status (rst 1))
           (:instance s14-physical-exp-request-expression-is-binary-for-any-prior-values
                      (env (s14-public-native-base 1 rx prior)))
           (:instance s14-real-exp-safety-needs-only-a-defined-fetched-operand-on-the-request-clock (rst 1))
           (:instance s14-real-exp-response-valid-is-the-preceding-qualified-request (rst 1))
           (:instance s14-previous-exp-response-safety-clears-the-actual-next-range-fault (rst 1))
           (:instance s14-exp-native-vcc-shadow-is-one-after-every-real-clock (rst 1))
           (:instance s14-no-exp-request-leaves-the-actual-endpoint-bit-defined (rst 1))
           (:instance s14-a-defined-selected-exp-operand-types-the-real-request-endpoint (rst 1))
           (:instance s14-arithmetic-exp-projection-has-the-real-register-low-bit
                      (label "exponential-valid") (path '("core" . "exp_valid"))
                      (state (s14-public-native-high prior 1 rx)))
           (:instance s14-arithmetic-range-flag-is-the-physical-register-slice
                      (state (s14-public-native-high prior 1 rx)))
           (:instance s14-arithmetic-exp-projection-has-the-real-register-low-bit
                      (label "exponential-endpoint") (path '("core" . "endpoint_select_q"))
                      (state (s14-public-native-high prior 1 rx)))
           (:instance s14-arithmetic-exp-limited-integer-types-the-register-bit
                      (word (svex-env-lookup (s14-public-register-key '("core" . "exp_valid"))
                                (s14-public-native-high prior 1 rx))))
           (:instance s14-arithmetic-exp-limited-integer-types-the-register-bit
                      (word (svex-env-lookup (s14-public-register-key '("core" . "exp_range"))
                                (s14-public-native-high prior 1 rx))))
           (:instance s14-arithmetic-exp-limited-integer-types-the-register-bit
                      (word (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q"))
                                (s14-public-native-high prior 1 rx)))))
     :in-theory (union-theories '(s14-arithmetic-exp-limited-integer-types-the-register-bit
          svex-env-check-boolmasks bitp (:e bitp) (:e m5d-vg-status-bit) (:e s14-public-register-key)
          (:e svar-p) (:e endp) (:e equal) (:e 4vec-boolmaskp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-reset-keeps-all-cursor-status-with-a-typed-old-endpoint
   (implies (and (bitp rx) (s14-native-cursor-status-state-known prior))
     (s14-native-cursor-status-state-known (s14-public-native-high prior 0 rx)))
   :hints (("Goal"
      :use (s14-cursor-status-is-known-after-reset-with-a-known-old-endpoint
            (:instance svex-env-check-boolmasks-correct
               (env prior) (boolmasks *s14-cursor-additional-status-masks*))
            (:instance svex-env-boolmasks-ok-necc
               (env prior) (boolmasks *s14-cursor-additional-status-masks*)
               (v (s14-public-register-key '("core" . "endpoint_select_q")))))
      :in-theory (union-theories '(s14-native-cursor-status-state-known
           s14-reset-state-actual s14-public-native-high (:e s14-public-register-key)
           (:e svar-boolmasks-p) (:e svar-boolmasks-lookup) (:e equal))
         (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-full-arithmetic-reset-status-supplies-the-nonraw-mask
   (implies (s14-native-cursor-status-state-known state)
     (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* state))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env state) (boolmasks *s14-cursor-additional-status-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (env state) (needed *s14-cursor-status-without-raw-exp-masks*)
                      (supplied *s14-cursor-additional-status-masks*)))
     :in-theory (union-theories '(s14-native-cursor-status-state-known
                                  (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p))
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-joined-four-plus-four-status-masks-cover-the-eight-rows
   (implies (and (svex-env-check-boolmasks *s14-arithmetic-service-successor-masks* state)
                 (svex-env-check-boolmasks *s14-arithmetic-exp-successor-masks* state))
     (svex-env-check-boolmasks *s14-cursor-status-after-iterative-and-raw-exp-masks* state))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env state) (boolmasks *s14-arithmetic-service-successor-masks*))
           (:instance svex-env-check-boolmasks-correct
                      (env state) (boolmasks *s14-arithmetic-exp-successor-masks*))
           (:instance s14-known-bits-cover-the-combined-mask-list
                      (env state) (front *s14-arithmetic-service-successor-masks*)
                      (back *s14-arithmetic-exp-successor-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (env state) (needed *s14-cursor-status-after-iterative-and-raw-exp-masks*)
                      (supplied (append *s14-arithmetic-service-successor-masks*
                                        *s14-arithmetic-exp-successor-masks*))))
     :in-theory (union-theories '((:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p)
                                  (:e binary-append)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-released-clock-supplies-nonraw-and-complete-arithmetic-status
  (let* ((base (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-cursor-status-state-known prior)
                  (s14-slow-extra-registers-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (s14-exp-physical-response-range-safe prior)
                  (s14-divider-request-denominator-positive base)
                  (implies (equal (svex-eval (s14-exp-native-next-request) base) 1)
                    (integerp (s14-scalar-actual-word :a t prior))))
      (and (m5d-vg-known-words base)
           (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
           (s14-native-cursor-status-state-known next)
           (s14-native-exp-latches-binary-p 8 next)
           (s14-exp-physical-response-range-safe next)
           (s14-iterative-registers-known next))))
  :hints (("Goal"
    :use ((:instance s14-four-fit14-exp-rows-are-known-after-the-released-edge)
          (:instance s14-the-real-clock-preserves-nineteen-non-exp-arithmetic-status-masks (rst 1))
          (:instance s14-joined-four-plus-four-status-masks-cover-the-eight-rows
                     (state (s14-public-native-high prior 1 rx)))
          (:instance s14-iterative-successor-mask-rejoins-the-non-raw-exp-cursor-status
                     (next (s14-public-native-high prior 1 rx)))
          (:instance s14-fit14-clock-supplies-the-full-arithmetic-cursor-mask-and-preserves-exp-state (rst 1))
          (:instance s14-raw-exp-status-completes-the-other-known-cursor-status-masks
                     (state (s14-public-native-high prior 1 rx))))
    :in-theory (union-theories '((:e bitp) (:e equal)
                                (:e remove-assoc-equal) (:e s14-public-register-key))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-physical-reset-establishes-all-arithmetic-status-from-a-known-endpoint
  (let ((next (s14-public-native-high prior 0 rx)))
    (implies (and (bitp rx) (s14-native-cursor-status-state-known prior))
      (and (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
           (s14-native-cursor-status-state-known next)
           (s14-exp-physical-response-range-safe next)
           (s14-iterative-registers-known next))))
  :hints (("Goal"
    :use (s14-arithmetic-reset-keeps-all-cursor-status-with-a-typed-old-endpoint
          s14-exp-response-is-safe-on-the-actual-asserted-reset-from-any-prior
          s14-iterative-status-and-counters-are-binary-from-every-physical-reset
          (:instance s14-full-arithmetic-reset-status-supplies-the-nonraw-mask
                     (state (s14-public-native-high prior 0 rx))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
