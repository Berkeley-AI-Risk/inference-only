(in-package "SV")
(include-book "source-sampled-pre-head-iterative-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-the-first-reference-argument-is-the-zero-numbered-argument
  (equal (nth 0 args) (car args))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd stories260k-fit03-the-released-divider-issue-derives-the-signed-width-of-its-reference-numerator
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car tx) :div)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (signed-byte-p 64 (cadar (cadr tx)))))
  :hints (("Goal"
           :use ((:instance s03-a-required-iterative-issue-word-encodes-the-exact-sampled-reference-operand (arg 0)))
           :in-theory (union-theories '(s03-signed-issue-word-agrees-p s03-iterative-issue-argument-count
                                        s03-the-first-reference-argument-is-the-zero-numbered-argument
                                        (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
