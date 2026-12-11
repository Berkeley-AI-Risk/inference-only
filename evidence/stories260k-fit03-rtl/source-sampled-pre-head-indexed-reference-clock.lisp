(in-package "SV")
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-numbered-indexed-rom-site-decodes-to-a-pre-head-transaction
  (let* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
         (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (member-equal pc '(1 48 76))
                  (equal (car decoded) (nth pc *s14-pc-insns*)))
      (and (member-equal (car tx) '(:embed :lut))
           (not (equal (car (caddr tx)) :logit)))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        acl2::tp-address member-equal car-cons cdr-cons
                                        (:e nth) (:e consp) (:e equal) (:e atom))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-aligned-sampled-reference-wait-clock-reports-the-indexed-rom-read
  (b* ((tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (member-equal pc '(1 48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (equal (mv-nth 1 (acl2::ts-core-clock rom sampled))
             (acl2::tp-reads (last (cadr tx)) owner))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (age 1))
                 s03-a-numbered-indexed-rom-site-decodes-to-a-pre-head-transaction
                 (:instance acl2::s03-the-reference-clock-reports-the-ordered-effects-of-the-latched-pre-head-transaction
                            (acl2::rom rom) (acl2::engine sampled)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p member-equal member-eq nth
                                          (:e equal) (:e nfix) (:e zp) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
