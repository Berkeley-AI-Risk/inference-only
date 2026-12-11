(in-package "SV")
(include-book "source-pre-head-observed-retirement-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(defund s03-expected-local-retirement-lane (bank dst value)
  (if (and (not (member-eq bank '(:kc :vc))) (equal bank (car dst)))
      (list (list bank dst value))
    nil))

(defun-sk s03-all-local-retirement-lanes-match-p (banks dst value pre post)
  (forall row
    (implies (member-equal row banks)
      (equal (s260-local-bank-rows (list row) t pre post)
             (s03-expected-local-retirement-lane (car row) dst value)))))

(local (defthmd s03-each-local-write-lane-is-unchanged-by-an-empty-suffix
  (equal (append (s260-observed-lane gate bank address value) nil)
         (s260-observed-lane gate bank address value))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane binary-append car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-observed-local-writes-consist-of-the-first-bank-and-the-remaining-banks
  (equal (s260-local-bank-rows (cons row rest) t pre post)
         (append (s260-local-bank-rows (list row) t pre post)
                 (s260-local-bank-rows rest t pre post)))
  :hints (("Goal"
           :expand ((s260-local-bank-rows (cons row rest) t pre post)
                    (s260-local-bank-rows (list row) t pre post)
                    (s260-local-bank-rows nil t pre post))
           :in-theory (union-theories '(s03-each-local-write-lane-is-unchanged-by-an-empty-suffix acl2::append-when-not-consp
                                        car-cons cdr-cons (:e equal) (:e binary-append) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-local-lane-contract-applies-to-each-bank-remaining-after-the-first
  (implies (s03-all-local-retirement-lanes-match-p banks dst value pre post)
    (s03-all-local-retirement-lanes-match-p (cdr banks) dst value pre post))
  :hints (("Goal"
           :expand ((s03-all-local-retirement-lanes-match-p (cdr banks) dst value pre post))
           :use ((:instance s03-all-local-retirement-lanes-match-p-necc
                            (row (s03-all-local-retirement-lanes-match-p-witness
                                   (cdr banks) dst value pre post))))
           :in-theory (union-theories '(member-equal endp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-appending-an-empty-tail-leaves-a-single-local-write-lane-intact
  (equal (append (s260-local-bank-rows (list row) t pre post) nil)
         (s260-local-bank-rows (list row) t pre post))
  :hints (("Goal"
           :expand ((s260-local-bank-rows (list row) t pre post)
                    (s260-local-bank-rows nil t pre post))
           :in-theory (union-theories '(s03-each-local-write-lane-is-unchanged-by-an-empty-suffix
                                        car-cons cdr-cons (:e equal) (:e binary-append) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-exact-local-retirement-lanes-produce-one-row-for-a-listed-local-destination
  (implies (and (no-duplicatesp-equal (strip-cars banks))
                (s03-all-local-retirement-lanes-match-p banks dst value pre post))
    (equal (s260-local-bank-rows banks t pre post)
           (if (member-equal (car dst) (strip-cars banks))
               (s03-expected-local-retirement-lane (car dst) dst value)
             nil)))
  :hints (("Goal"
           :induct (len banks)
           :expand ((strip-cars banks) (s260-local-bank-rows nil t pre post))
           :in-theory (union-theories '(len endp member-equal no-duplicatesp-equal
                                        s03-expected-local-retirement-lane
                                        car-cons cdr-cons cons-equal acl2::cons-car-cdr
                                        s03-appending-an-empty-tail-leaves-a-single-local-write-lane-intact
                                        acl2::append-when-not-consp
                                        (:e binary-append) (:e endp) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :expand ((s260-local-bank-rows banks t pre post) (strip-cars banks)))
          ("Subgoal *1/1"
           :use (s03-the-local-lane-contract-applies-to-each-bank-remaining-after-the-first
                 (:instance s03-all-local-retirement-lanes-match-p-necc (row (car banks)))
                 (:instance s03-the-observed-local-writes-consist-of-the-first-bank-and-the-remaining-banks
                            (row (car banks)) (rest (cdr banks)))))))
