(in-package "SV")

(include-book "native-fetch-rotary-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-operand-response" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-fetch-exp-lane (endpoint)
  (nth (if endpoint 45 44) acl2::*s14-native-event-lanes*))

(assert-event
 (and (eq (car (s14-fetch-exp-lane nil)) :exp)
      (eq (car (s14-fetch-exp-lane t)) :exp)
      (equal (nth 1 (s14-fetch-exp-lane nil)) 0)
      (equal (nth 1 (s14-fetch-exp-lane t)) 4096)
      (equal (len (nth 4 (s14-fetch-exp-lane nil))) 12)
      (equal (len (nth 6 (s14-fetch-exp-lane nil))) 31)
      (null (nth 4 (s14-fetch-exp-lane t)))
      (equal (nth 8 (s14-fetch-exp-lane nil)) 0)
      (equal (nth 8 (s14-fetch-exp-lane t)) 0)
      (equal (s14-lane-word (s14-fetch-exp-lane t) nil nil) 121)))

(defund s14-fetch-exp-operand-term ()
  (s14-public-previous-term '("exp address operand" ("core" . "a_operand") 64)))

(defund s14-fetch-exp-signed-operand-term ()
  (svex-call 'signx (list 64 (s14-fetch-exp-operand-term))))

(defund s14-fetch-exp-below-endpoint-term ()
  (m5d-vg-test '< (s14-fetch-exp-signed-operand-term) 4096))

(defund s14-fetch-exp-canonical-low-index-term ()
  (s14-effect-when-equal
    (m5d-vg-test '< (s14-fetch-exp-signed-operand-term) 0)
    1 0 (s14-public-limit-term 12 (s14-fetch-exp-operand-term))))

(defund s14-fetch-exp-enable-term (endpoint)
  (s14-snapshot-wire-expression (nth 2 (s14-fetch-exp-lane endpoint))))

(defund s14-fetch-exp-observer-index-term ()
  (s14-effect-word-expression (nth 4 (s14-fetch-exp-lane nil))))

(defund s14-fetch-exp-response-observer-term ()
  (s14-fetch-compiled-post-vector (nth 6 (s14-fetch-exp-lane nil))))

(defund s14-fetch-exp-response-parent-risen-term ()
  (let ((seq (car (s14-machine-tables))))
    (s14-public-rising-form (svex-subst (m5d-vg-pack (m5d-vg-exp-contacts 31)) seq)
                            seq (cadddr (s14-machine-tables)))))

(defund s14-fetch-exp-observer-terms (n)
  (let* ((req (s14-exp-native-next-request))
         (below (s14-fetch-exp-below-endpoint-term))
         (index (s14-fetch-exp-canonical-low-index-term))
         (response (s14-fetch-exp-response-parent-risen-term))
         (on-table (m5d-vg-all (list req below)))
         (endpoint (s14-effect-when-equal below 1 0 1)))
    (case n
      (0 (list req 1 (s14-fetch-exp-enable-term nil) below))
      (1 (list req 1 (s14-fetch-exp-enable-term t) endpoint))
      (2 (list on-table 1 (s14-fetch-exp-observer-index-term) index))
      (3 (list on-table 1 (s14-exp-fitted-address-on-the-physical-setup-half-clock) index))
      (4 (list (s14-public-unsigned-check 31 response) -1
               (s14-fetch-exp-response-observer-term) response))
      (otherwise (list req 1 (s14-public-risen-term *s14-native-exp-endpoint-row*) endpoint)))))

(defund s14-fetch-exp-observer-unsubstituted (n)
  (let ((terms (s14-fetch-exp-observer-terms n)))
    (s14-effect-when-equal (car terms) (cadr terms)
      (s14-public-bit-difference (caddr terms) (cadddr terms)) 0)))

(defund s14-fetch-exp-observer-difference (n)
  (m5d-kv-specialize (s14-fetch-exp-observer-unsubstituted n)))

(defund s14-fetch-exp-observer-masks (n)
  (if (equal n 4) nil *s14-exp-operand-prior-masks*))

(defun s14-fetch-check-exp-observer (n name)
  (declare (xargs :mode :program))
  (let* ((delta (s14-fetch-exp-observer-difference n))
         (masks (s14-fetch-exp-observer-masks n))
         (proof (s14-public-proof-for-difference delta masks)))
    `(defthmd ,name
       (implies (svex-env-boolmasks-ok env (s14-fetch-exp-observer-masks ,n))
         (equal (svex-eval (s14-fetch-exp-observer-difference ,n) env) 0))
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-fetch-exp-observer-difference ,n))
                 (bools (s14-fetch-exp-observer-masks ,n)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-fetch-exp-observer-difference)
                     (:e s14-fetch-exp-observer-masks)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
         :do-not-induct t)))))

(make-event (value (s14-fetch-check-exp-observer 0 's14-fit14-exp-low-enable-compares-to-the-original-clamp)))
(make-event (value (s14-fetch-check-exp-observer 1 's14-fit14-exp-endpoint-enable-compares-to-the-original-clamp)))
(make-event (value (s14-fetch-check-exp-observer 2 's14-fit14-exp-observed-index-compares-to-the-original-clamp)))
(make-event (value (s14-fetch-check-exp-observer 3 's14-fit14-exp-rom-route-compares-to-the-original-clamp)))
(make-event (value (s14-fetch-check-exp-observer 4 's14-fit14-exp-observer-compares-to-the-actual-response-word)))
(make-event (value (s14-fetch-check-exp-observer 5 's14-fit14-exp-captured-endpoint-compares-to-the-original-clamp)))

(local
 (defthmd s14-fetch-exp-guard-expected-result-is-a-constant-integer
   (integerp (cadr (s14-fetch-exp-observer-terms n)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-exp-observer-terms (:e equal) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not-induct t))
   :rule-classes :type-prescription))

(defthmd s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms
  (let ((env (s14-public-native-base 1 rx prior))
        (terms (s14-fetch-exp-observer-terms n)))
    (implies (and (natp n) (< n 6)
                  (svex-env-boolmasks-ok env (s14-fetch-exp-observer-masks n))
                  (equal (svex-eval (car terms) env) (cadr terms)))
      (equal (svex-eval (caddr terms) env) (svex-eval (cadddr terms) env))))
  :hints (("Goal"
    :cases ((equal n 0) (equal n 1) (equal n 2) (equal n 3) (equal n 4) (equal n 5))
    :use ((:instance s14-fit14-exp-low-enable-compares-to-the-original-clamp
               (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fit14-exp-endpoint-enable-compares-to-the-original-clamp
               (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fit14-exp-observed-index-compares-to-the-original-clamp
               (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fit14-exp-rom-route-compares-to-the-original-clamp
               (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fit14-exp-observer-compares-to-the-actual-response-word
               (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fit14-exp-captured-endpoint-compares-to-the-original-clamp
               (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
               (term (s14-fetch-exp-observer-unsubstituted n))))
    :in-theory (union-theories '(s14-fetch-exp-observer-difference s14-fetch-exp-observer-unsubstituted
           s14-effect-fit-selects-on-real-four-valued-equality s14-public-bit-difference-means-unequal
           s14-event-routed-eval-int s14-fetch-exp-guard-expected-result-is-a-constant-integer
           svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) (:e <) natp
           (:e s14-fetch-exp-observer-masks))
         (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
