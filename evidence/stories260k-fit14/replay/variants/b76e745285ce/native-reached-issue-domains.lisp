(in-package "SV")

(include-book "native-reached-issue-fast"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-products"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-slow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-b"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-retirement-guarded" :dir :fit14-issue-retirement
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-retirement-selector-uses-the-same-disjoint-issue-sites
   (let ((fastp (member-equal pc *s14-fast-certified-sites*))
         (productp (member-equal pc *s14-native-product-clock-sites*))
         (slowp (member-equal pc (append *s14-root-sites* *s14-div-sites*))))
     (and (implies productp (not fastp))
          (implies slowp (and (not fastp) (not productp)))
          (implies (or (member-equal pc '(29 37 38 39))
                       (member-equal pc *s14-product-sites-using-retained-b*)
                       (member-equal pc *s14-intake-iterative-sites-using-retained-b*))
            (member-equal pc '(24 25 27 29 30 31 32 33 35 37 38 39)))))
   :hints (("Goal" :in-theory (union-theories '(member-equal (:e binary-append)
       (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
     (theory 'minimal-theory))))))

(defthmd s14-checked-age-two-domains-provide-both-issue-and-retirement-inputs
  (b* ((issue (s14-intake-age-two-state entry rx0 rx1))
       (env (s14-public-native-base 1 rx issue))
       (fastp (member-equal pc *s14-fast-certified-sites*))
       (productp (member-equal pc *s14-native-product-clock-sites*))
       (slowp (member-equal pc (append *s14-root-sites* *s14-div-sites*))))
    (implies (and (or fastp productp slowp)
                  (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc '(24 25 27 29 30 31 32 33 35 37 38 39))
                    (integerp (svex-eval (s14-arithmetic-source-word "b") env)))
                  (implies (and fastp (equal (car (s14-progress-decode pc pos)) 2))
                    (s14-reached-short-exp-return-p issue rx))
                  (implies slowp (s14-reached-iterative-idle-p (s14-iterative-root-site-p pc) issue)))
      (and (s14-issue-selected-engine-data-p pc issue rx (acl2::tp-get :txn ref))
           (s14-physical-selected-retirement-inputs-p issue rx pc i j k ell pos
             (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :cases ((member-equal pc *s14-fast-certified-sites*)
            (member-equal pc *s14-native-product-clock-sites*)
            (member-equal pc *s14-root-sites*))
    :use (s14-retirement-selector-uses-the-same-disjoint-issue-sites
          s14-fast-issue-numeric-provider-supplies-the-selected-engine-inputs
          s14-product-issue-numeric-provider-supplies-the-selected-engine-inputs
          s14-slow-issue-numeric-provider-supplies-the-selected-engine-inputs
          s14-slow-issue-retains-the-original-decomposed-args)
    :in-theory (union-theories '(s14-issue-reference-at-reached-site-p
          s14-physical-selected-retirement-inputs-p s14-sampled-retirement-engine-inputs-p
          s14-slow-issue-original-input-domain-p s14-iterative-root-site-p
          (:e binary-append) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
