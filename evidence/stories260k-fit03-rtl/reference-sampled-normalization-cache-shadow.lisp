(in-package "ACL2")
(include-book "reference-sampled-normalization-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/sets" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-core-clock-can-only-remove-keys-from-the-numerical-cache-disagreement-set
  (implies (subsetp-equal dirty *m5d-head-writes*)
    (subsetp-equal (cadr (m5d-cache-shadow-step rom greedy shadow dirty)) *m5d-head-writes*))
  :hints (("Goal"
           :in-theory (union-theories '(m5d-cache-shadow-step subsetp-of-remove2
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-taking-the-completed-clock-count-from-a-whole-plan-recovers-the-prefix
  (implies (and (true-listp completed) (equal whole (append completed remaining)))
    (equal (take (- (len whole) (len remaining)) whole) completed))
  :hints (("Goal" :in-theory (enable take-of-append) :do-not-induct t))))

(local (defthm s03-the-canonical-shadow-at-a-block-start-is-the-literal-completed-plan-prefix
  (let* ((tape (tp-get :tape greedy))
         (plan (tp-get :plan greedy)))
    (implies (and (m5d-canonical-prefix-p rom greedy shadow) (equal (tp-get :index greedy) 0)
                  (true-listp prefix) (equal (tp-plan 0 (len tape)) (append prefix plan)))
      (equal shadow (tp-run-plan prefix nil rom tape))))
  :hints (("Goal"
           :use ((:instance s03-taking-the-completed-clock-count-from-a-whole-plan-recovers-the-prefix
                            (completed prefix) (whole (tp-plan 0 (len (tp-get :tape greedy))))
                            (remaining (tp-get :plan greedy))))
           :in-theory (e/d (m5d-canonical-prefix-p m5d-canonical-active-block m5d-fresh-block-prefix-ram
                            s14-reference-span)
                           (tp-plan tp-run-plan tp-get tp-decode m5d-cache-shadow-step))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-the-reference-final-normalization-begins-with-the-literal-token-plan
  (implies (and (natp pos) (equal (len tape) (1+ pos)))
    (and (equal (tp-run-plan (m5d-prior-clock-blocks 90 0 pos) nil rom tape)
                (s03-fresh-model-before-final-normalization rom tape))
         (true-listp (m5d-prior-clock-blocks 90 0 pos))))
  :hints (("Goal"
           :use ((:instance m5d-the-complete-regions-at-the-physical-site-give-the-trained-reference-state
                            (pc 90) (ell 0)))
           :in-theory (e/d (m5d-prior-clock-blocks s03-fresh-model-before-final-normalization take)
                           (m5d-previous-regions m5d-region-blocks tp-run-plan s14-run-token-prefix))
           :do-not-induct t))))

(local (defthmd s03-the-final-normalization-entry-cursor-points-to-the-first-final-block
  (equal (m5d-logical-cursor (list 1 0 90 0 0 0 0 0 pos pos))
         (list (m5d-remaining-plan 90 0 pos pos) 0 0))
  :hints (("Goal"
           :in-theory (e/d (m5d-logical-cursor m5d-flat-index nth)
                           (m5d-remaining-plan m5d-source-block))
           :do-not-induct t))))

(defthm stories260k-fit03-the-shadow-at-the-reached-final-normalization-entry-is-the-fresh-reference-activation-state
  (let ((tape (tp-get :tape sampled))
        (cursor (list 1 0 90 0 0 0 0 0 pos pos)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (equal (m5d-reference-cursor greedy) (m5d-logical-cursor cursor))
                  (m5d-live-coordinate-p 90 0 0 0 0 0 pos pos)
                  (equal (len tape) (1+ pos)))
      (equal shadow (s03-fresh-model-before-final-normalization rom tape))))
  :hints (("Goal"
           :use (s03-the-reference-final-normalization-begins-with-the-literal-token-plan
                 s03-the-final-normalization-entry-cursor-points-to-the-first-final-block
                 (:instance m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
                            (pc 90) (ell 0) (limit pos))
                 (:instance s03-the-canonical-shadow-at-a-block-start-is-the-literal-completed-plan-prefix
                            (prefix (m5d-prior-clock-blocks 90 0 pos)))
                 (:instance s03-the-reference-final-normalization-begins-with-the-literal-token-plan
                            (tape (tp-get :tape sampled))))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                                        m5d-reference-cursor m5d-live-coordinate-p m5d-hardware-coordinate-p
                                        car-cons cdr-cons cons-equal (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
