(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-cdf-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-setting-one-reference-field-preserves-the-other-fields
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-the-reference-terminal-sampler-clock-starts-a-reply-and-releases-the-sampler
  (let* ((prefix (tp-get :prefix sampled))
         (mass (tp-get :row-data sampled))
         (target (tp-get :target sampled))
         (selected (tp-get :selected sampled))
         (token (if (ts-cdf-cross-p prefix mass target) 511 selected))
         (tape (tp-get :tape sampled))
         (rng (tp-get :rng sampled))
         (next (mv-nth 0 (ts-sample-clock rom sampled))))
    (implies (and (equal (tp-get :phase sampled) :cross) (equal (tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected))
      (and (equal (tp-get :tx next) (list (tp-frame #x5a #x81 token) 0))
           (equal (tp-get :phase next) nil)
           (equal (tp-get :partial next) nil)
           (equal (tp-get :wait next) 0)
           (equal (tp-get :cached next) (len tape))
           (equal (tp-get :tape next) (append tape (list token)))
           (equal (tp-get :seed next) (tp-get :seed sampled))
           (equal (tp-get :rng next) (ts-advance rng))
           (equal (tp-get :rx next) (tp-get :rx sampled)))))
  :hints (("Goal"
           :use s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
           :in-theory (union-theories '(s03-setting-one-reference-field-preserves-the-other-fields
                                        tp-reply ts-update mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
  (let* ((rx (tp-get :rx sampled))
       (prefix (tp-get :prefix sampled))
       (mass (tp-get :row-data sampled))
       (target (tp-get :target sampled))
       (selected (tp-get :selected sampled))
       (token (if (ts-cdf-cross-p prefix mass target) 511 selected))
       (tape (tp-get :tape sampled))
       (rng (tp-get :rng sampled))
       (next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (not (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (equal (tp-get :phase sampled) :cross) (equal (tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected))
      (and (equal (tp-get :tx next) (list (tp-frame #x5a #x81 token) 0))
           (equal (tp-get :phase next) nil)
           (equal (tp-get :partial next) nil)
           (equal (tp-get :wait next) 0)
           (equal (tp-get :cached next) (len tape))
           (equal (tp-get :tape next) (append tape (list token)))
           (equal (tp-get :seed next) (tp-get :seed sampled))
           (equal (tp-get :rng next) (ts-advance rng))
           (equal (tp-get :rx next) (tp-rx (cadr pins) rx)))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-terminal-sampler-clock-starts-a-reply-and-releases-the-sampler
                            (sampled
                             (ts-update
                              (list :partial (mv-nth 1 (ts-parse (nth 6 (tp-get :rx sampled))
                                                               (tp-get :partial sampled) (tp-get :wait sampled)))
                                    :wait (mv-nth 2 (ts-parse (nth 6 (tp-get :rx sampled))
                                                            (tp-get :partial sampled) (tp-get :wait sampled))))
                              (tp-set :rx (tp-rx (cadr pins) (tp-get :rx sampled)) sampled)))))
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                                        s03-setting-one-reference-field-preserves-the-other-fields
                                        car-cons cdr-cons (:e endp) (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
