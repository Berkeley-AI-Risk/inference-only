; The special contacts discharge their positions in the original V2 intake and ISSUE lists.
(in-package "SV")

(include-book "native-special-fetch-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-special-and-other-role-contacts-p (roles args pc prior rx0 rx1 rx2)
  (if (endp roles)
      t
    (b* ((role (car roles))
         (bank (s14-role-name role))
         (argument (car args))
         (reads0 (s14-intake-ordered-rows pc prior rx0))
         (issue (s14-intake-age-two-state prior rx0 rx1)))
      (and (if (s14-special-fetch-role-p bank)
               (s14-special-sampled-role-checks-p bank argument pc prior rx0 rx1 rx2)
             (and (s14-fetch-history-intake-contacts-p (list role) (list argument)
                                                       reads0 prior rx0 rx1 rx2)
                  (s14-short-issue-held-source-p role (s14-intake-history-addresses pc prior rx0 rx1)
                    (s14-public-native-pre issue 1 rx2)
                    (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue)))))
           (s14-special-and-other-role-contacts-p (cdr roles) (cdr args) pc prior rx0 rx1 rx2)))))

(local
 (defthmd s14-special-held-source-depends-on-the-role-name
   (implies (s14-special-fetch-role-p (s14-role-name role))
     (equal (s14-short-issue-held-source-p role rows pre payload)
            (s14-short-issue-held-source-p (s14-role-name role) rows pre payload)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-special-fetch-role-p s14-role-name
           s14-short-issue-held-source-p s14-fast-role-value member-equal
           (:e assoc-equal) (:e equal) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-special-intake-contact-depends-on-the-role-name
   (implies (s14-special-fetch-role-p (s14-role-name role))
     (equal (s14-fetch-history-intake-contacts-p (list role) (list argument)
                                                reads0 prior rx0 rx1 rx2)
            (s14-fetch-history-intake-contacts-p (list (s14-role-name role)) (list argument)
                                                reads0 prior rx0 rx1 rx2)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-special-fetch-role-p s14-role-name
           s14-fetch-history-intake-contacts-p member-equal
           (:e equal) (:e endp) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-special-sampled-bank-witness-is-the-head-role-contact
   (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
        (bank (s14-role-name role)))
     (implies (and (s14-special-fetch-role-p bank)
                   (s14-special-sampled-role-checks-p bank argument pc prior rx0 rx1 rx2))
       (and (s14-fetch-history-intake-contacts-p (list role) (list argument)
             (s14-intake-ordered-rows pc prior rx0) prior rx0 rx1 rx2)
            (s14-short-issue-held-source-p role (s14-intake-history-addresses pc prior rx0 rx1)
              (s14-public-native-pre issue 1 rx2)
              (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))))
   :hints (("Goal"
     :use ((:instance s14-special-intake-contact-depends-on-the-role-name
             (reads0 (s14-intake-ordered-rows pc prior rx0)))
           (:instance s14-special-held-source-depends-on-the-role-name
             (rows (s14-intake-history-addresses pc prior rx0 rx1))
             (pre (s14-public-native-pre (s14-intake-age-two-state prior rx0 rx1) 1 rx2))
             (payload (s14-fast-age-two-payload
                        (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))))
     :in-theory (union-theories '(s14-special-sampled-role-checks-p) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-intake-contacts-compose-the-head-and-the-rest
   (implies (consp roles)
     (equal (s14-fetch-history-intake-contacts-p roles args reads0 prior rx0 rx1 rx2)
       (and (s14-fetch-history-intake-contacts-p (list (car roles)) (list (car args))
                                                reads0 prior rx0 rx1 rx2)
            (s14-fetch-history-intake-contacts-p (cdr roles) (cdr args)
                                                reads0 prior rx0 rx1 rx2))))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-history-intake-contacts-p endp
           (:e endp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-checked-special-and-other-roles-form-the-full-intake-and-held-contact-lists
  (b* ((issue (s14-intake-age-two-state prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (s14-special-and-other-role-contacts-p roles args pc prior rx0 rx1 rx2)
      (and (s14-fetch-history-intake-contacts-p roles args (s14-intake-ordered-rows pc prior rx0)
                                               prior rx0 rx1 rx2)
           (s14-short-issue-held-sources-p roles (s14-intake-history-addresses pc prior rx0 rx1)
                                           pre payload))))
  :hints (("Goal"
    :induct (s14-special-and-other-role-contacts-p roles args pc prior rx0 rx1 rx2)
    :in-theory (union-theories '(s14-special-and-other-role-contacts-p
          s14-short-issue-held-sources-p
          endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-special-sampled-bank-witness-is-the-head-role-contact
            (role (car roles)) (argument (car args)))
          (:instance s14-intake-contacts-compose-the-head-and-the-rest
            (reads0 (s14-intake-ordered-rows pc prior rx0)))))
   ("Subgoal *1/1"
    :expand ((s14-fetch-history-intake-contacts-p roles args
                (s14-intake-ordered-rows pc prior rx0) prior rx0 rx1 rx2)))))

(defthmd s14-two-original-fetch-samples-supply-the-v2-intake-and-held-issue-contacts
  (b* ((rom (acl2::stories260k-fixed-rom))
       (middle (s14-public-native-high prior 1 rx0))
       ((mv ref1 & &) (acl2::tp-cycle (list 1 rx0) edge rom ref))
       ((mv & gh1) (s14-fetch-observer-rise prior rx0 edge ghost))
       ((mv & gh2) (s14-fetch-observer-rise middle rx1 (1+ edge) gh1))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
               (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))
       (args (cadr tx))
       (issue (s14-intake-age-two-state prior rx0 rx1)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-special-and-other-role-contacts-p roles args pc prior rx0 rx1 rx2))
      (and (s14-fetch-history-intake-contacts-p roles args (s14-intake-ordered-rows pc prior rx0)
                                               prior rx0 rx1 rx2)
           (s14-issue-held-fetch-roles-match-p pc issue rx2 gh2))))
  :hints (("Goal"
    :use (s14-fetch-history-age-two-transaction-is-the-actual-original-slot
          (:instance s14-checked-special-and-other-roles-form-the-full-intake-and-held-contact-lists
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (args (cadr (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
                           (acl2::tp-get :ram ref) (acl2::stories260k-fixed-rom)
                           (acl2::tp-get :tape ref))))))
    :in-theory (union-theories '(s14-issue-held-fetch-roles-match-p car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
