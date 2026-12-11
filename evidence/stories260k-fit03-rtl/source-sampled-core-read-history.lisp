(in-package "SV")
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-reference-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-removing-another-read-bank-preserves-the-first-read-at-this-bank
  (implies (not (equal (car row) key))
    (equal (assoc-equal key (remove1-equal row rows))
           (assoc-equal key rows)))
  :hints (("Goal" :induct (remove1-equal row rows)
           :in-theory (enable assoc-equal remove1-equal)
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-a-successful-read-lookup-has-the-selected-key
  (implies (and (alistp rows) (assoc-equal key rows))
    (and (consp (assoc-equal key rows))
         (equal (car (assoc-equal key rows)) key)))
  :hints (("Goal" :induct (assoc-equal key rows)
           :in-theory (enable assoc-equal alistp)))))

(local (defthmd s03-removing-one-measured-row-preserves-the-read-alist
  (implies (alistp rows) (alistp (remove1-equal row rows)))
  :hints (("Goal" :induct (remove1-equal row rows)
           :in-theory (enable alistp remove1-equal)))))

(defthmd s03-ordering-the-measured-reads-preserves-the-first-row-at-every-bank
  (implies (alistp rows)
    (equal (assoc-equal key (s260-reorder-source-reads roles rows))
           (assoc-equal key rows)))
  :hints (("Goal" :induct (s260-reorder-source-reads roles rows)
           :in-theory (union-theories '(s260-reorder-source-reads assoc-equal
                                        s03-removing-another-read-bank-preserves-the-first-read-at-this-bank
                                        s03-removing-one-measured-row-preserves-the-read-alist
                                        s03-a-successful-read-lookup-has-the-selected-key
                                        endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))

(defthmd s03-ordering-the-measured-reads-preserves-the-numbered-argument-agreement
  (implies (alistp rows)
    (equal (s03-operand-roles-read-their-numbered-reference-arguments-p
             roles args (s260-reorder-source-reads order rows))
           (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows)))
  :hints (("Goal" :induct (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows)
           :in-theory (union-theories '(s03-operand-roles-read-their-numbered-reference-arguments-p
                                        s03-ordering-the-measured-reads-preserves-the-first-row-at-every-bank)
                                      (theory 'minimal-theory)))))

(defthmd s03-the-active-service-observer-keeps-the-owner-and-saves-the-measured-read-list
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       (owner (car ghost))
       (earlier-reads (cadr ghost))
       ((mv & & reads &) (s03-observed-core-edge prior pins owner earlier-reads)))
    (implies (and (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0) (equal (s260-pin "done" pre) 0)
                  (equal (s260-pin "core_busy" pre) 1))
      (equal (mv-nth 2 (s03-observe-sampled-source-edge prior pins edge ghost))
             (list owner (append (if (equal (s260-core-pin "age" pre) 0) nil earlier-reads) reads)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-observed-core-edge
                                        s03-sampled-observer-next-ownership mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
