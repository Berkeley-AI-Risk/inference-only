(in-package "SV")
(include-book "source-sampled-pre-head-reference-fetch-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-evaluated-reference-arguments-are-a-proper-list-of-the-template-length
  (and (true-listp (acl2::tp-args operands indexes ram rom tape))
       (equal (len (acl2::tp-args operands indexes ram rom tape)) (len operands)))
  :hints (("Goal"
           :induct (len operands)
           :in-theory (union-theories '(acl2::tp-args len true-listp car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-ending-a-reference-argument-list-with-a-lookup-keeps-its-numbered-direct-prefix
  (implies (and (natp arg) (< arg (len arguments)))
    (equal (nth arg (append arguments (list lookup))) (nth arg arguments)))
  :hints (("Goal" :induct (nth arg arguments) :in-theory (enable nth len binary-append)))))

(local (defthmd s03-the-arguments-before-the-appended-indexed-fetch-are-unchanged
  (implies (true-listp arguments)
    (equal (butlast (append arguments (list lookup)) 1) arguments))
  :hints (("Goal" :in-theory (enable butlast acl2::len-of-append acl2::take-of-len-free)
           :do-not-induct t))))

(defthmd s03-the-direct-sampled-reference-arguments-are-the-evaluated-declared-operands
  (let ((decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (equal (s03-sampled-direct-fetch-arguments (acl2::s03-sampled-decoded-transaction rom sampled))
           (acl2::tp-args (cddar decoded) (cadr decoded) (acl2::tp-get :ram sampled)
                          rom (acl2::tp-get :tape sampled))))
  :hints (("Goal"
           :use ((:instance s03-evaluated-reference-arguments-are-a-proper-list-of-the-template-length
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(s03-sampled-direct-fetch-arguments acl2::s03-sampled-decoded-transaction
                                        acl2::tp-transaction s03-the-arguments-before-the-appended-indexed-fetch-are-unchanged
                                        car-cons cdr-cons member-equal (:e equal) (:e eq) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-numbered-direct-fetch-arguments-agree-with-the-full-sampled-reference-transaction
  (let* ((operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
         (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (natp arg) (< arg (len operands)))
      (equal (nth arg (s03-sampled-direct-fetch-arguments tx)) (nth arg (cadr tx)))))
  :hints (("Goal"
           :use (s03-the-direct-sampled-reference-arguments-are-the-evaluated-declared-operands
                 (:instance s03-evaluated-reference-arguments-are-a-proper-list-of-the-template-length
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        s03-ending-a-reference-argument-list-with-a-lookup-keeps-its-numbered-direct-prefix
                                        car-cons cdr-cons (:e equal) (:e eq) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
