(in-package "SV")
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observer-reference-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-an-observed-access-lane-always-returns-an-alist
  (alistp (s260-observed-lane gate bank address value))
  :hints (("Goal" :in-theory (enable s260-observed-lane)))))

(local (defthmd s03-local-bank-rows-form-an-alist-for-every-observation
  (alistp (s260-local-bank-rows banks writep pre post))
  :hints (("Goal" :induct (s260-local-bank-rows banks writep pre post)
           :in-theory (e/d (s260-local-bank-rows s03-an-observed-access-lane-always-returns-an-alist)
                           (s260-pin s260-core-pin s260-pin-word s260-address-from-pins s260-scalar-write-gate
                            s260-port-values s260-scalar-fetch-ports s260-common-enable))))))

(defthmd s03-the-complete-physical-reads-form-an-alist-for-every-observation
  (alistp (s260-source-access-rows nil pre post))
  :hints (("Goal"
           :in-theory (e/d (s260-source-access-rows s260-kv-half-row s260-tape-row s260-rom-rows
                            s03-local-bank-rows-form-an-alist-for-every-observation
                            s03-an-observed-access-lane-always-returns-an-alist)
                           (s260-local-bank-rows s260-pin s260-core-pin s260-pin-word s260-port-values
                            s260-common-enable s260-address-from-pins s260-observed-lane))
           :do-not-induct t)))

(defthmd s03-a-direct-template-read-resolves-to-the-same-address-bank
  (let ((address (acl2::tp-address operand indexes)))
    (implies (and (consp operand) (not (and (eq (car operand) :rom) (eq (cadr operand) :exp))))
      (and (consp address)
           (equal (s260-observed-read-bank-for-address address) (s14-read-bank operand)))))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-address s260-observed-read-bank-for-address s14-read-bank)
                           (acl2::tp-index acl2::tp-indices))
           :do-not-induct t)))

(defun s03-reference-read-roles-match-their-key-types-p (roles args)
  (if (endp roles) t
    (let ((role (car roles)) (address (caar args)))
      (and (if (eq role :immediate) (eq address :immediate)
             (and (consp address) (equal (s260-observed-read-bank-for-address address) role)))
           (s03-reference-read-roles-match-their-key-types-p (cdr roles) (cdr args))))))

(local (defthmd s03-each-reference-typed-role-looks-up-an-observed-row-of-its-type
  (let ((row (assoc-equal bank rows)))
    (implies (and (s03-reference-read-roles-match-their-key-types-p roles args)
                  (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows)
                  (member-equal bank roles) row)
      (s260-observed-read-row-p row)))
  :hints (("Goal"
           :induct (s03-reference-read-roles-match-their-key-types-p roles args)
           :in-theory (union-theories '(s03-reference-read-roles-match-their-key-types-p
                                        s03-operand-roles-read-their-numbered-reference-arguments-p
                                        s260-observed-read-row-p member-equal car-cons cdr-cons endp)
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(local (defun-sk s03-all-members-are-typed-read-rows-p (rows)
  (forall row (implies (member-equal row rows) (s260-observed-read-row-p row)))))

(local (defthmd s03-every-sublist-of-typed-row-members-is-a-typed-read-list
  (implies (and (subsetp-equal sub rows) (s03-all-members-are-typed-read-rows-p rows))
    (s260-observed-read-rows-p sub))
  :hints (("Goal"
           :induct (len sub)
           :in-theory (union-theories '(len subsetp-equal s260-observed-read-rows-p endp)
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1" :use ((:instance s03-all-members-are-typed-read-rows-p-necc (row (car sub))))))))

(local (defthmd s03-a-present-alist-entry-is-a-pair
  (implies (and (alistp rows) (member-equal row rows)) (consp row))
  :hints (("Goal" :induct (len rows) :in-theory (enable alistp member-equal)))))

(local (defthmd s03-covered-distinct-read-members-have-the-types-of-their-argument-keys
  (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
                (subsetp-equal (strip-cars rows) roles)
                (s03-reference-read-roles-match-their-key-types-p roles args)
                (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows))
    (s03-all-members-are-typed-read-rows-p rows))
  :hints (("Goal"
           :expand ((s03-all-members-are-typed-read-rows-p rows))
           :use ((:instance s03-a-present-alist-entry-is-a-pair (row (s03-all-members-are-typed-read-rows-p-witness rows)))
                 (:instance s260-bank-of-a-read-row-is-present (row (s03-all-members-are-typed-read-rows-p-witness rows)))
                 (:instance s260-a-fetched-row-is-the-lookup-for-its-bank
                            (row (s03-all-members-are-typed-read-rows-p-witness rows)))
                 (:instance acl2::subsetp-member (acl2::a (car (s03-all-members-are-typed-read-rows-p-witness rows)))
                            (acl2::x (strip-cars rows)) (acl2::y roles))
                 (:instance s03-each-reference-typed-role-looks-up-an-observed-row-of-its-type
                            (bank (car (s03-all-members-are-typed-read-rows-p-witness rows)))))
           :in-theory (union-theories '((:e consp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-covered-distinct-fetch-rows-have-the-types-of-the-numbered-reference-arguments
  (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
                (subsetp-equal (strip-cars rows) roles)
                (s03-reference-read-roles-match-their-key-types-p roles args)
                (equal (len roles) (len args))
                (s03-each-numbered-fetch-role-reports-its-argument-p roles args rows))
    (s260-observed-read-rows-p rows))
  :hints (("Goal"
           :use (s03-numbered-fetch-role-agreement-establishes-agreement-for-the-complete-argument-list
                 s03-covered-distinct-read-members-have-the-types-of-their-argument-keys
                 (:instance s03-every-sublist-of-typed-row-members-is-a-typed-read-list (sub rows)))
           :in-theory (union-theories '(acl2::subsetp-refl) (theory 'minimal-theory))
           :do-not-induct t)))
