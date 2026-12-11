(in-package "ACL2")
(include-book "reference-sampled-working-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-reference-command-field-update-selects-the-appropriate-alist-entry
  (equal (tp-get field (tp-set key value state))
         (if (equal field key) value (tp-get field state)))
  :hints (("Goal" :induct (put-assoc-equal key value state)
           :in-theory (enable tp-get tp-set)))))

(local (defthmd s03-an-active-core-clock-frames-the-parser-result-and-cached-length
  (implies (member-equal field '(:partial :wait :cached))
    (equal (tp-get field (mv-nth 0 (ts-core-clock rom state))) (tp-get field state)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock ts-score ts-write-row ts-update mv-nth
                                        s03-a-reference-command-field-update-selects-the-appropriate-alist-entry
                                        member-equal car-cons cdr-cons (:e equal) (:e endp)
                                        (:e zp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
  (mv-let (packet partial wait)
    (ts-parse (nth 6 (tp-get :rx state)) (tp-get :partial state) (tp-get :wait state))
    (declare (ignore packet))
    (let ((next (mv-nth 0 (ts-cycle pins edge rom state))))
      (implies (and (equal (car pins) 1) (not (tp-get :tx state)) (consp (tp-get :plan state))
                    (not (s03-sampled-reference-receives-clear-p state)))
        (and (equal (tp-get :partial next) partial)
             (equal (tp-get :wait next) wait)
             (equal (tp-get :cached next) (tp-get :cached state))))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-active-reference-dispatch-performs-the-core-clock-unless-clear-wins
                                        s03-an-active-core-clock-frames-the-parser-result-and-cached-length
                                        s03-a-reference-command-field-update-selects-the-appropriate-alist-entry
                                        endp car-cons cdr-cons (:e member-equal) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
