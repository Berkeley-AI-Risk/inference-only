(in-package "SV")
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defun s03-reference-pre-head-destinations-are-ordinary-p (count)
  (if (zp count)
      t
    (let ((destination (cadr (nth (1- count) *s14-pc-insns*))))
      (and (consp destination) (not (equal (car destination) :logit))
           (s03-reference-pre-head-destinations-are-ordinary-p (1- count)))))))

(local (defthmd s03-a-pre-head-destination-is-an-address-without-the-vocabulary-bank
  (b* ((destination (cadr (nth pc *s14-pc-insns*))))
    (implies (and (natp pc) (< pc (nfix count))
                  (s03-reference-pre-head-destinations-are-ordinary-p count))
      (and (consp destination) (not (equal (car destination) :logit)))))
  :hints (("Goal" :induct (s03-reference-pre-head-destinations-are-ordinary-p count)
           :in-theory (e/d (s03-reference-pre-head-destinations-are-ordinary-p) (nth))))))

(local (defthmd s03-a-pre-head-reference-transaction-has-no-vocabulary-score-destination
  (let ((decoded (acl2::s03-sampled-decoded-instruction sampled))
        (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (natp pc) (< pc 98) (equal (car decoded) (nth pc *s14-pc-insns*)))
      (not (equal (car (nth 2 tx)) :logit))))
  :hints (("Goal"
           :use ((:instance s03-a-pre-head-destination-is-an-address-without-the-vocabulary-bank (count 98)))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        acl2::tp-address nth car-cons cdr-cons (:e zp) (:e binary-+)
                                        (:e s03-reference-pre-head-destinations-are-ordinary-p)
                                        (:e nfix) (:e equal) (:e atom))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-aligned-sampled-pre-head-retirement-reports-the-exact-reference-write
  (b* ((tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (consp (acl2::tp-get :plan sampled))
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
      (equal (mv-nth 1 (acl2::ts-core-clock rom sampled))
             (list (list :write owner (nth 2 tx) (nth 3 tx))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 s03-a-pre-head-reference-transaction-has-no-vocabulary-score-destination
                 (:instance acl2::s03-the-reference-clock-reports-the-ordered-effects-of-the-latched-pre-head-transaction
                            (acl2::rom rom) (acl2::engine sampled)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p
                                          (:e member-equal) (:e equal) (:e nfix) (:e zp) (:e <) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
