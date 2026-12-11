(in-package "SV")
(include-book "source-sampled-core-read-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-appending-a-measured-read-keeps-earlier-lookups
  (implies (alistp reads)
    (equal (assoc-equal key (append reads later))
           (or (assoc-equal key reads) (assoc-equal key later))))
  :hints (("Goal" :induct (len reads)
           :in-theory (enable assoc-equal alistp binary-append)
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-appending-a-real-indexed-read-keeps-each-numbered-direct-operand
  (implies (and (alistp reads) (s03-operand-roles-read-their-numbered-reference-arguments-p roles args reads)
                (not (assoc-equal :immediate later)))
    (s03-operand-roles-read-their-numbered-reference-arguments-p roles args (append reads later)))
  :hints (("Goal" :induct (s03-operand-roles-read-their-numbered-reference-arguments-p roles args reads)
           :in-theory (union-theories '(s03-operand-roles-read-their-numbered-reference-arguments-p
                                        s03-appending-a-measured-read-keeps-earlier-lookups
                                        car-cons cdr-cons (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-matching-two-contiguous-role-groups-matches-their-complete-operand-list
  (implies (and (s03-operand-roles-read-their-numbered-reference-arguments-p direct-roles direct-args rows)
                (s03-operand-roles-read-their-numbered-reference-arguments-p later-roles later-args rows))
    (s03-operand-roles-read-their-numbered-reference-arguments-p
      (append direct-roles later-roles) (append direct-args later-args) rows))
  :hints (("Goal" :induct (s03-operand-roles-read-their-numbered-reference-arguments-p direct-roles direct-args rows)
           :in-theory (union-theories '(s03-operand-roles-read-their-numbered-reference-arguments-p
                                        binary-append endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-the-single-indexed-row-is-only-visible-under-its-actual-bank
  (equal (assoc-equal lookup (list (list bank key value)))
         (if (equal lookup bank) (list bank key value) nil))
  :hints (("Goal" :in-theory (enable assoc-equal)))))

(defthmd s03-an-indexed-wait-read-completes-the-ordered-operands-after-the-direct-fetch
  (implies (and (alistp reads) (s03-operand-roles-read-their-numbered-reference-arguments-p roles args reads)
                (member-equal bank '(:weights :exp))
                (not (assoc-equal bank reads)) (consp key))
    (s03-operand-roles-read-their-numbered-reference-arguments-p
      (append roles (list bank)) (append args (list (list key value)))
      (append reads (list (list bank key value)))))
  :hints (("Goal"
           :use ((:instance s03-appending-a-real-indexed-read-keeps-each-numbered-direct-operand
                            (later (list (list bank key value))))
                 (:instance s03-matching-two-contiguous-role-groups-matches-their-complete-operand-list
                            (direct-roles roles) (direct-args args)
                            (later-roles (list bank)) (later-args (list (list key value)))
                            (rows (append reads (list (list bank key value))))))
           :expand ((s03-operand-roles-read-their-numbered-reference-arguments-p
                      (list bank) (list (list key value)) (append reads (list (list bank key value)))))
           :in-theory (union-theories '(s03-appending-a-measured-read-keeps-earlier-lookups
                                        s03-the-single-indexed-row-is-only-visible-under-its-actual-bank
                                        s03-operand-roles-read-their-numbered-reference-arguments-p
                                        member-equal car-cons cdr-cons (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
