(in-package "ACL2")
(include-book "reference-sampled-normalization-cache-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-the-canonical-shadow-at-instruction-zero-contains-the-completed-blocks
  (let* ((tape (tp-get :tape greedy))
         (full (tp-plan 0 (len tape)))
         (remaining (tp-get :plan greedy)))
    (implies (and (m5d-canonical-prefix-p rom greedy shadow)
                  (equal (tp-get :index greedy) 0)
                  (true-listp prefix)
                  (equal full (append prefix remaining)))
      (equal shadow (tp-run-plan prefix nil rom tape))))
  :hints (("Goal"
           :use ((:instance take-of-append
                            (n (len prefix)) (x prefix) (y (tp-get :plan greedy))))
           :in-theory (e/d (m5d-canonical-prefix-p m5d-canonical-active-block m5d-fresh-block-prefix-ram
                            s14-reference-span)
                           (tp-plan tp-run-plan tp-get tp-decode take take-of-append))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-pc98-starts-at-age-and-index-zero-in-a-final-position
  (implies (and (natp pos) (< pos 128))
    (and (m5d-hardware-coordinate-p 98 0 pos pos)
         (equal (m5d-logical-cursor (list 1 0 98 0 0 0 0 0 pos pos))
                (list (m5d-remaining-plan 98 0 pos pos) 0 0))))
  :hints (("Goal"
           :in-theory (e/d (m5d-hardware-coordinate-p m5d-logical-cursor m5d-flat-index nth)
                           (m5d-remaining-plan m5d-source-block))
           :do-not-induct t))))

(local (defthmd s03-the-completed-pc98-blocks-are-a-proper-list
  (true-listp (m5d-prior-clock-blocks 98 0 pos))
  :hints (("Goal"
           :in-theory (e/d (m5d-prior-clock-blocks m5d-previous-regions true-listp-of-append)
                           (m5d-positions take m5d-layout m5d-region-blocks binary-append))
           :do-not-induct t))))

(local (defthmd s03-the-fitted-pc98-prefix-is-the-result-of-running-the-completed-blocks
  (equal (m5d-computational-prefix-at-site 98 0 0 pos rom tape)
         (tp-run-plan (m5d-prior-clock-blocks 98 0 pos) nil rom tape))
  :hints (("Goal"
           :expand ((:free (block ram) (s14-reference-span 0 0 block ram rom tape)))
           :in-theory (union-theories '(m5d-computational-prefix-at-site (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-adding-zero-to-a-natural-position-preserves-the-position
  (implies (natp pos) (equal (+ 0 pos) pos))))

(defthm stories260k-fit03-the-logit-clear-boundary-has-the-canonical-fresh-normalized-state
  (let ((tape (tp-get :tape sampled))
        (cursor (list 1 0 98 0 0 0 0 0 pos pos)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (equal (m5d-reference-cursor greedy) (m5d-logical-cursor cursor))
                  (natp pos) (< pos 128) (equal (len tape) (1+ pos)))
      (equal shadow
             (tp-run-plan (tp-rms :final :x 64 0 pos)
                          (s03-fresh-model-before-final-normalization rom tape) rom tape))))
  :hints (("Goal"
           :use (s03-pc98-starts-at-age-and-index-zero-in-a-final-position
                 s03-the-completed-pc98-blocks-are-a-proper-list
                 (:instance m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
                            (pc 98) (ell 0) (limit pos))
                 (:instance s03-the-canonical-shadow-at-instruction-zero-contains-the-completed-blocks
                            (prefix (m5d-prior-clock-blocks 98 0 pos)))
                 (:instance s03-the-fitted-pc98-prefix-is-the-result-of-running-the-completed-blocks
                            (tape (tp-get :tape greedy)))
                 (:instance stories260k-fit03-the-reference-ram-at-logit-clear-entry-contains-the-fresh-final-normalization
                            (tape (tp-get :tape greedy)) (ell 0)))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                                        m5d-reference-cursor s03-adding-zero-to-a-natural-position-preserves-the-position
                                        car-cons cdr-cons cons-equal len natp fold-consts-in-+ default-+-1 default-+-2 fix (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
