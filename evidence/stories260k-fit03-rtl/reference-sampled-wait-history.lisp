(in-package "ACL2")
(include-book "reference-sampled-empty-wait"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-reply-clock-wait-update-leaves-other-fields-visible
  (implies (not (equal key field))
    (equal (assoc-equal key (tp-set field value s)) (assoc-equal key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-writing-an-existing-reference-field-keeps-its-association-present
  (assoc-equal field (tp-set field value s))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-the-released-reply-successor-preserves-the-wait-word-and-has-receiver-and-parser-fields
  (let ((next (mv-nth 0 (ts-cycle pin edge rom reference))))
    (implies (and (equal (car pin) 1) (tp-get :tx reference) (assoc-equal :partial reference))
      (and (assoc-equal :rx next) (assoc-equal :partial next)
           (equal (tp-get :wait next) (tp-get :wait reference))
           (not (mv-nth 2 (ts-cycle pin edge rom reference))))))
  :hints (("Goal"
           :in-theory (e/d (ts-cycle tp-get s03-a-reply-clock-wait-update-leaves-other-fields-visible
                            s03-writing-an-existing-reference-field-keeps-its-association-present)
                           (tp-set ts-parse ts-dispatch tp-tx-advance tp-rx))
           :do-not-induct t))))

(local (defthmd s03-the-reference-transmit-bit-does-not-depend-on-the-wait-word
  (equal (tp-get :tx (tp-set :wait count s)) (tp-get :tx s))
  :hints (("Goal" :in-theory (enable tp-get s03-a-reply-clock-wait-update-leaves-other-fields-visible)))))

(local (defun s03-reference-wait-history-induction (pins records edge rom reference)
  (if (endp pins) (list records edge reference)
    (mv-let (next effects commit) (ts-cycle (car pins) edge rom reference)
      (declare (ignore effects commit))
      (s03-reference-wait-history-induction (cdr pins) (cdr records) (1+ edge) rom next)))))

(defthmd s03-normalizing-an-empty-reference-wait-preserves-every-observed-service-history
  (implies (and (assoc-equal :rx reference) (assoc-equal :partial reference))
    (equal (ts-matches pins records edge rom (tp-set :wait (nfix (tp-get :wait reference)) reference))
           (ts-matches pins records edge rom reference)))
  :hints (("Goal"
           :induct (s03-reference-wait-history-induction pins records edge rom reference)
           :expand ((ts-matches pins records edge rom reference)
                    (ts-matches pins records edge rom (tp-set :wait (nfix (tp-get :wait reference)) reference)))
           :in-theory (union-theories '((:induction s03-reference-wait-history-induction)
                                        s03-normalizing-the-reference-wait-word-preserves-the-cycle-and-only-normalizes-a-reply-successor
                                        s03-the-released-reply-successor-preserves-the-wait-word-and-has-receiver-and-parser-fields
                                        s03-the-reference-transmit-bit-does-not-depend-on-the-wait-word
                                        endp mv-nth car-cons cdr-cons
                                        (:e equal) (:e eql) (:e consp))
                                      (theory 'minimal-theory)))))
