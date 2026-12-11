(in-package "ACL2")
(include-book "reference-sampled-normalization-slot-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/butlast" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-removing-the-final-two-logit-blocks-recovers-the-actual-normalization-prefix
  (implies (and (true-listp prefix) (true-listp untouched) (equal (len untouched) 2))
    (equal (butlast (append prefix untouched) 2) prefix))
  :hints (("Goal" :induct (len prefix)
           :in-theory (enable butlast take))))

(defthmd s03-a-checked-reference-normalization-history-returns-a-true-prefix-if-it-started-with-one
  (let ((checked (s03-reference-prefix-history pins edge rom engine prefix untouched)))
    (implies (and (true-listp prefix) (car checked))
      (true-listp (cdr checked))))
  :hints (("Goal"
           :induct (s03-reference-prefix-history pins edge rom engine prefix untouched)
           :in-theory (union-theories '(s03-reference-prefix-history s03-reference-prefix-after-clock
                                        true-listp endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
