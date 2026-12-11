(in-package "ACL2")
(include-book "reference-sampled-working-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/butlast" :dir :system))

(defthmd s03-a-new-sampled-plan-is-a-proper-list
  (true-listp (ts-core-plan start tape))
  :hints (("Goal" :in-theory (enable ts-core-plan butlast))))

(local (defthmd s03-a-reference-working-clock-set-retains-the-other-fields
  (equal (tp-get field (tp-set key val s))
         (if (equal field key) val (tp-get field s)))
  :hints (("Goal"
           :induct (put-assoc-equal key val s)
           :in-theory (enable tp-set tp-get put-assoc-equal)))))

(local (defthmd s03-writing-a-sampled-logit-row-preserves-the-list-of-work-blocks
  (equal (tp-get :plan (ts-score index value s)) (tp-get :plan s))
  :hints (("Goal"
           :in-theory (union-theories '(ts-score ts-update ts-write-row car-cons cdr-cons endp
                                        s03-a-reference-working-clock-set-retains-the-other-fields
                                        (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-active-sampled-core-clock-cannot-make-a-proper-plan-improper
  (implies (true-listp (tp-get :plan s))
    (true-listp (tp-get :plan (mv-nth 0 (ts-core-clock rom s)))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock ts-update endp mv-nth
                                        s03-a-reference-working-clock-set-retains-the-other-fields
                                        s03-writing-a-sampled-logit-row-preserves-the-list-of-work-blocks
                                        car-cons cdr-cons true-listp (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-sampled-service-clock-keeps-the-working-plan-proper-and-retains-the-logical-tape
  (let ((next (mv-nth 0 (ts-cycle pin edge rom s))))
    (implies (and (equal (car pin) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                  (not (s03-sampled-reference-receives-clear-p s))
                  (true-listp (tp-get :plan s)))
      (and (true-listp (tp-get :plan next))
           (equal (tp-get :tape next) (tp-get :tape s)))))
  :hints (("Goal"
           :use (s03-an-active-sampled-core-clock-cannot-make-a-proper-plan-improper
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                            (pins pin) (field :plan))
                 (:instance s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                            (pins pin) (field :tape)))
           :in-theory (union-theories '((:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
