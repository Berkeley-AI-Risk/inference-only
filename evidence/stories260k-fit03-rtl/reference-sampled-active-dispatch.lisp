(in-package "ACL2")
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampled-reference-clear-frame-p (packet)
  (let ((frame (if (eq packet :timeout) nil packet)))
    (and (not (eql (cadr frame) 3))
         (eql (tp-kind frame) 2)
         (eql (tp-token frame) 0))))

(defund s03-sampled-reference-receives-clear-p (s)
  (mv-let (packet partial wait)
    (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))
    (declare (ignore partial wait))
    (s03-sampled-reference-clear-frame-p packet)))

(local (defthmd s03-sampled-transport-update-preserves-unrelated-fields
  (equal (tp-get field (tp-set key value s))
         (if (equal key field) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
  (implies (and (tp-get :phase s) (not (tp-get :plan s))
                (not (s03-sampled-reference-clear-frame-p packet)))
    (equal (ts-dispatch rom packet edge s) (ts-sample-clock rom s)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-dispatch s03-sampled-reference-clear-frame-p (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-reference-sampler-events-and-commit-are-independent-of-receiver-and-parser-updates
  (let ((transport (tp-set field value s)))
    (implies (member-equal field '(:rx :partial :wait))
      (and (equal (mv-nth 1 (ts-sample-clock rom transport)) (mv-nth 1 (ts-sample-clock rom s)))
           (equal (mv-nth 2 (ts-sample-clock rom transport)) (mv-nth 2 (ts-sample-clock rom s))))))
  :hints (("Goal"
           :cases ((equal field :rx) (equal field :partial))
           :in-theory (union-theories '(ts-sample-clock ts-update ts-row
                                        s03-sampled-transport-update-preserves-unrelated-fields
                                        member-equal binary-append mv-nth car-cons cdr-cons
                                        (:e binary-+) (:e zp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
  (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s)) (tp-get :phase s)
                (not (s03-sampled-reference-receives-clear-p s)))
    (and (equal (mv-nth 1 (ts-cycle pins edge rom s)) (mv-nth 1 (ts-sample-clock rom s)))
         (equal (mv-nth 2 (ts-cycle pins edge rom s)) (mv-nth 2 (ts-sample-clock rom s)))))
  :hints (("Goal"
           :in-theory
           (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                             s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                             s03-reference-sampler-events-and-commit-are-independent-of-receiver-and-parser-updates
                             s03-sampled-transport-update-preserves-unrelated-fields
                             member-equal endp car-cons cdr-cons (:e equal) (:e eql))
                           (theory 'minimal-theory))
           :do-not-induct t)))
