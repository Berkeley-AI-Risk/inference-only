; Apply the checked bank rows to each scheduled operand position.
(in-package "SV")

(include-book "native-joint-ordered-issue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-a-first-operand-position-is-checked-by-its-bank
   (implies (s14-fetch-history-bank-provider-p bank (acons bank arg rest) rows)
     (s14-fetch-history-bank-provider-p bank (list (cons bank arg)) rows))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-history-bank-provider-p s14-fetch-history-bank-arguments
           s14-fetch-history-row-matches-arguments acons (:e endp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-checked-bank-rows-qualify-every-original-operand-position
  (let ((positions (s14-fetch-history-positions roles args)))
    (implies (and (subsetp-equal (s14-role-names roles) banks)
                  (s14-fetch-history-bank-providers-p banks positions rows))
      (s14-issue-sampled-operand-rows-p positions rows)))
  :hints (("Goal"
    :induct (s14-fetch-history-positions roles args)
    :in-theory (e/d (s14-fetch-history-positions s14-issue-sampled-operand-rows-p
                     s14-fetch-history-bank-providers-drop-the-first-position
                     s14-fetch-history-provider-lookup s14-a-first-operand-position-is-checked-by-its-bank
                     s14-role-names subsetp-equal)
                    (s14-fetch-history-bank-providers-p s14-fetch-history-bank-provider-p
                     s14-role-name assoc-equal nth)))
   ("Subgoal *1/2"
    :use ((:instance s14-fetch-history-provider-lookup (bank (s14-role-name (car roles)))
             (positions (s14-fetch-history-positions roles args)))
          (:instance s14-a-first-operand-position-is-checked-by-its-bank
             (bank (s14-role-name (car roles))) (arg (car args))
             (rest (s14-fetch-history-positions (cdr roles) (cdr args))))))))

(defthmd s14-a-checked-fitted-fetch-qualifies-the-individual-issue-rows
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (natp pc) (< pc 104) (s14-fetch-history-fitted-bank-data-p prior rx ref))
      (s14-issue-sampled-operand-rows-p (s14-fetch-history-positions-at-clock prior ref)
                                       (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
    :use ((:instance s14-fetch-history-every-observed-site-has-its-exact-literal-roles
             (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-checked-bank-rows-qualify-every-original-operand-position
             (roles (cadr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-native-observer-roles*)))
             (args (cadr (s14-m1-effective-txn ref (acl2::stories260k-fixed-rom))))
             (banks *s14-fetch-history-banks*)
             (rows (s14-fetch-observer-table-rows
                     (nth 2 (m5d-vg-cursor-view prior)) (nfix (acl2::tp-get :age ref)) prior rx))))
    :in-theory (union-theories '(s14-fetch-history-positions-at-clock s14-fetch-history-fitted-bank-data-p)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
