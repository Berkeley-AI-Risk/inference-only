(in-package "SV")
(include-book "source-sampled-pre-head-direct-reference-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-indexed-reference-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-appended-indexed-argument-is-the-last-reference-argument
  (equal (last (append prefix (list arg))) (list arg))
  :hints (("Goal" :induct (len prefix)
           :in-theory (enable last binary-append)))))

(local (defthmd s03-an-indexed-reference-transaction-appends-a-single-rom-argument
  (let* ((tx (acl2::tp-transaction decoded ram rom tape))
         (args (cadr tx))
         (suffix (last args)))
    (implies (member-equal (caar decoded) '(:embed :lut))
      (and (equal (car tx) (caar decoded))
           (equal args (append (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape) suffix))
           (equal suffix (list (list (caar suffix) (cadar suffix))))
           (consp (caar suffix))
           (equal (acl2::tp-reads suffix owner) (list (list :read owner (caar suffix) (cadar suffix)))))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-transaction acl2::tp-reads member-equal
                                        s03-an-appended-indexed-argument-is-the-last-reference-argument
                                        endp car-cons cdr-cons (:e equal) (:e eql) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-numbered-indexed-lookup-sites-have-the-reference-rom-operations
  (implies (member-equal pc '(1 48 76))
    (equal (car (nth pc *s14-pc-insns*)) (if (equal pc 1) :embed :lut)))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e nth) (:e equal) (:e car))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-aligned-indexed-wait-reference-argument-list-ends-in-its-one-reported-rom-read
  (b* ((cursor (list 1 0 pc 1 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (suffix (last (cadr tx)))
       (key (caar suffix))
       (value (cadar suffix))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (member-equal pc '(1 48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled)))
      (and (equal (car tx) (if (equal pc 1) :embed :lut))
           (equal (cadr tx) (append (s03-sampled-direct-fetch-arguments tx) (list (list key value))))
           (consp key)
           (equal (mv-nth 1 (acl2::ts-core-clock rom sampled))
                  (list (list :read owner key value))))))
  :hints (("Goal"
           :use (s03-the-numbered-indexed-lookup-sites-have-the-reference-rom-operations
                 s03-the-aligned-sampled-reference-wait-clock-reports-the-indexed-rom-read
                 (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (age 1))
                 s03-the-direct-sampled-reference-arguments-are-the-evaluated-declared-operands
                 (:instance s03-an-indexed-reference-transaction-appends-a-single-rom-argument
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))
                            (owner (acl2::tp-get :owner sampled))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::s03-sampled-decoded-transaction
                                        member-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
