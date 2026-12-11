(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-sampling-service-update-selects-the-written-field
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-a-preterminal-reference-sampler-clock-frames-the-command-fields
  (let ((clock (ts-sample-clock rom s)))
    (implies (and (implies (equal (tp-get :phase s) :cross)
                           (< (nfix (tp-get :row s)) 511))
                  (member-equal field '(:rx :partial :wait :tx :owner :seed :rng :cached :tape)))
      (and (equal (tp-get field (mv-nth 0 clock)) (tp-get field s))
           (not (mv-nth 2 clock)))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-sample-clock ts-update ts-write-row
                                        s03-a-sampling-service-update-selects-the-written-field
                                        mv-nth member-equal car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defund s03-reference-preterminal-transport-successor (pins s)
  (mv-let (packet partial wait)
    (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))
    (declare (ignore packet))
    (ts-update (list :partial partial :wait wait)
               (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))

(defthmd s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
  (let* ((parser (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s)))
         (clock (ts-cycle pins edge rom s))
         (next (mv-nth 0 clock)))
    (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                  (tp-get :phase s) (not (s03-sampled-reference-receives-clear-p s))
                  (implies (equal (tp-get :phase s) :cross) (< (nfix (tp-get :row s)) 511))
                  (member-equal field '(:tx :owner :seed :rng :cached :tape)))
      (and (equal (tp-get field next) (tp-get field s))
           (equal (tp-get :partial next) (mv-nth 1 parser))
           (equal (tp-get :wait next) (mv-nth 2 parser))
           (not (mv-nth 2 clock)))))
  :hints (("Goal"
           :use ((:instance s03-a-preterminal-reference-sampler-clock-frames-the-command-fields
                            (s (s03-reference-preterminal-transport-successor pins s)) (field :tx))
                 (:instance s03-a-preterminal-reference-sampler-clock-frames-the-command-fields
                            (s (s03-reference-preterminal-transport-successor pins s)) (field :partial))
                 (:instance s03-a-preterminal-reference-sampler-clock-frames-the-command-fields
                            (s (s03-reference-preterminal-transport-successor pins s)) (field :wait)))
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-reference-preterminal-transport-successor
                                        s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                                        s03-a-preterminal-reference-sampler-clock-frames-the-command-fields
                                        s03-a-sampling-service-update-selects-the-written-field
                                        member-equal endp car-cons cdr-cons (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
