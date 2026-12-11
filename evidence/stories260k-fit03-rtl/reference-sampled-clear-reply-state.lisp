(in-package "ACL2")
(include-book "reference-sampled-clear-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-wait-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-clear-reply-field-update-exposes-its-value-and-keeps-the-other-pairs
  (equal (assoc-equal key (tp-set field value s))
         (if (equal key field) (cons field value) (assoc-equal key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-set put-assoc-equal assoc-equal)))))

(defthmd s03-the-reference-clear-reply-has-an-empty-session-and-a-normalizable-wait-word
  (let* ((next (mv-nth 0 (ts-cycle pin edge rom s)))
         (seed (tp-get :seed s)))
    (implies (and (equal (car pin) 1) (not (tp-get :tx s)) (s03-sampled-reference-receives-clear-p s))
      (and (assoc-equal :rx next) (assoc-equal :partial next)
           (not (tp-get :partial next)) (equal (nfix (tp-get :wait next)) 0)
           (not (tp-get :tape next)) (equal (nfix (tp-get :cached next)) 0)
           (not (tp-get :plan next)) (not (tp-get :phase next))
           (equal (tp-get :seed next) seed) (equal (tp-get :rng next) (ts-initial seed))
           (equal (tp-get :tx next) (list (tp-frame #x5a #x82 0) 0)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                            (pins pin) (sampled s)))
           :in-theory (union-theories '(tp-get tp-reply ts-update mv-nth car-cons cdr-cons
                                        s03-the-clear-reply-field-update-exposes-its-value-and-keeps-the-other-pairs
                                        (:e equal) (:e endp) (:e assoc-equal) (:e nfix) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
