(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-updating-a-reference-field-keeps-distinct-fields
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
  (let* ((rx-next (tp-rx (cadr pins) (tp-get :rx sampled)))
         (seed (tp-get :seed sampled))
         (rng (ts-initial seed))
         (cleared (ts-update (list :rx rx-next :seed seed :rng rng) nil)))
    (implies (and (equal (car pins) 1)
                  (not (tp-get :tx sampled))
                  (s03-sampled-reference-receives-clear-p sampled))
      (equal (ts-cycle pins edge rom sampled)
             (mv (tp-reply #x82 0 cleared)
                 (list (list :invalidate edge) (list :rewind edge rng))
                 nil))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-cycle ts-dispatch
                                        s03-sampled-reference-receives-clear-p s03-sampled-reference-clear-frame-p
                                        s03-updating-a-reference-field-keeps-distinct-fields ts-update
                                        car-cons cdr-cons (:e endp) (:e equal) (:e eql) (:e eq))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
