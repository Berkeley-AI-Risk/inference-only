(in-package "ACL2")
(include-book "reference-sampled-preterminal-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-timing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
  (implies (and (equal (tp-get :phase s) :cross)
                (< 1 (s03-reference-sampler-clocks-left s)))
    (< (nfix (tp-get :row s)) 511))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-sampler-clocks-left) (tp-get))
           :do-not-induct t)))

(local (defthmd s03-a-sampler-update-selects-the-key-that-is-written
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-a-sampling-clock-never-starts-a-new-core-plan
  (equal (tp-get :plan (mv-nth 0 (ts-sample-clock rom s))) (tp-get :plan s))
  :hints (("Goal"
           :in-theory (union-theories '(ts-sample-clock ts-update ts-write-row tp-reply
                                        s03-a-sampler-update-selects-the-key-that-is-written
                                        mv-nth member-equal car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-reference-sampler-pin-before-completion-keeps-the-owner-and-no-core-or-transmit-work
  (let ((next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                  (s03-reference-sampler-timing-ready-p s)
                  (< 1 (s03-reference-sampler-clocks-left s))
                  (not (s03-sampled-reference-receives-clear-p s)))
      (and (not (tp-get :plan next))
           (not (tp-get :tx next))
           (equal (tp-get :owner next) (tp-get :owner s)))))
  :hints (("Goal"
           :use (s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                 (:instance s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                            (field :tx))
                 (:instance s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                            (field :owner)))
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                                        s03-a-sampling-clock-never-starts-a-new-core-plan
                                        s03-a-sampler-update-selects-the-key-that-is-written
                                        s03-reference-sampler-timing-ready-p
                                        member-equal car-cons cdr-cons
                                        (:e equal) (:e eql) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
