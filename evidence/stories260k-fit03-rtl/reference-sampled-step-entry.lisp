(in-package "ACL2")
(include-book "reference-sampled-step-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-reading-one-assigned-reference-field
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-reassigning-a-reference-field-is-idempotent
  (equal (tp-set key value (tp-set key value s)) (tp-set key value s))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-set put-assoc-equal)))))

(local (defthmd s03-other-reference-field-updates-preserve-an-installed-value
  (implies (and (not (equal key other)) (equal (tp-set key value s) s))
    (equal (tp-set key value (tp-set other word s)) (tp-set other word s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-set put-assoc-equal)))))

; Reapplying the launch setters is an exact alist identity after ts-dispatch
; has installed the keys. No equivalence based on alist order is needed.
(local (defthmd s03-an-installed-step-plan-is-already-a-started-engine
  (let ((next (ts-update (list :plan plan :index 0 :age 0 :owner owner) s)))
    (equal (m5d-start-engine plan owner next) next))
  :hints (("Goal"
           :in-theory (union-theories '(ts-update m5d-start-engine
                                        s03-reassigning-a-reference-field-is-idempotent
                                        s03-other-reference-field-updates-preserve-an-installed-value
                                        car-cons cdr-cons (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-actual-reference-step-successor-is-the-started-engine-with-its-original-tape-and-cache
  (let* ((tape (tp-get :tape sampled))
         (cached (tp-get :cached sampled))
         (next (mv-nth 0 (ts-cycle pins edge rom sampled)))
         (plan (ts-core-plan cached tape)))
    (implies (and (equal (car pins) 1)
                  (not (tp-get :tx sampled)) (not (tp-get :plan sampled)) (not (tp-get :phase sampled))
                  (consp tape) (<= (len tape) *tp-context*)
                  (s03-sampled-reference-receives-step-p sampled))
      (and (equal (m5d-start-engine plan edge next) next)
           (equal (tp-get :tape next) tape)
           (equal (tp-get :cached next) cached)
           (equal (tp-get :ram next) (tp-get :ram sampled))
           (equal (tp-get :owner next) edge)
           (not (tp-get :tx next))
           (implies (m5d-idle-numerical-p sampled rom) (m5d-idle-numerical-p next rom)))))
  :hints (("Goal"
           :use (s03-a-released-idle-step-starts-the-cached-suffix-without-a-reply-or-commit
                 (:instance s03-an-installed-step-plan-is-already-a-started-engine
                            (plan (ts-core-plan (tp-get :cached sampled) (tp-get :tape sampled)))
                            (owner edge)
                            (s (ts-update (list :partial nil :wait 0)
                                 (tp-set :rx (tp-rx (cadr pins) (tp-get :rx sampled)) sampled)))))
           :in-theory (union-theories '(m5d-idle-numerical-p s03-reading-one-assigned-reference-field
                                        ts-update mv-nth car-cons cdr-cons (:e zp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
