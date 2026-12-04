(in-package "SV")

(include-book "native-reached-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-issue-data" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "trained-read-ranges" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defund s14-fast-site-argument-roles-p (pc)
   (let ((roles (cadr (nth pc *s14-native-observer-roles*)))
         (op (s14-issue-fitted-code pc)))
     (and (equal (s14-ordinary-approved-engine pc) :fast)
          (member-equal pc *s14-short-issue-sites*)
          (consp roles)
          (implies (<= 2 (s14-probe-arity op)) (consp (cdr roles)))
          (implies (equal op :embed) (and (consp (cdr roles)) (consp (cddr roles))))
          (iff (equal op :lut) (equal (car (nth pc *s14-native-observer-roles*)) :lut))
          (implies (equal op :lut)
            (and (consp (cdr roles)) (equal (cadr roles) :exp) (equal (car (nth pc *s14-pc-insns*)) :lut)
                 (equal (cddr (nth pc *s14-pc-insns*)) '((:a)))))))))

(local
 (defun s14-fast-site-list-argument-roles-p (sites)
   (or (endp sites)
       (and (s14-fast-site-argument-roles-p (car sites))
            (s14-fast-site-list-argument-roles-p (cdr sites))))))

(local (assert-event (and (equal (len *s14-fast-certified-sites*) 50)
                          (s14-fast-site-list-argument-roles-p *s14-fast-certified-sites*))))

(local
 (defthmd s14-fast-catalog-has-the-selected-argument-roles
   (implies (and (member-equal pc sites) (s14-fast-site-list-argument-roles-p sites))
     (s14-fast-site-argument-roles-p pc))
   :hints (("Goal" :induct (s14-fast-site-list-argument-roles-p sites)
     :in-theory (union-theories '(s14-fast-site-list-argument-roles-p
            member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-all-50-fast-issues-have-the-original-shape-and-selected-word-widths
  (implies (and (member-equal pc *s14-fast-certified-sites*)
                (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
    (s14-short-issue-arguments-fit-p (s14-ordinary-approved-engine pc)
                                    (s14-issue-fitted-code pc) (cadr (acl2::tp-get :txn ref))))
  :hints (("Goal"
    :use (s14-checked-issue-intake-supplies-the-actual-original-argument-shape
          (:instance s14-fast-catalog-has-the-selected-argument-roles
            (sites *s14-fast-certified-sites*))
          (:instance s14-first-three-selected-issue-words-have-their-decoded-widths
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (payload (s14-fast-age-two-payload
                       (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
          (:instance s14-checked-issue-intake-matches-each-actual-original-argument-value (n 0))
          (:instance s14-checked-issue-intake-matches-each-actual-original-argument-value (n 1))
          (:instance s14-checked-issue-intake-matches-each-actual-original-argument-value (n 2)))
    :in-theory (union-theories '(s14-fast-site-argument-roles-p
          (:e s14-fast-site-list-argument-roles-p) s14-short-issue-arguments-fit-p s14-issue-value
          nth len (:e zp) (:e binary-+) (:e natp) (:e <) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-original-lut-index-clamps-to-the-trained-table
   (let ((i (max 0 (min 4096 x))))
     (implies (integerp x) (and (natp i) (<= i 4096))))
   :hints (("Goal" :in-theory (enable min max natp)))))

(local
 (defthmd s14-single-argument-original-lut-reads-the-positive-trained-table
   (let* ((rom (acl2::stories260k-fixed-rom))
          (value (cadr (nth 1 (cadr (acl2::tp-transaction decoded ram rom tape))))))
     (implies (and (equal (caar decoded) :lut) (equal (cddar decoded) '((:a))))
       (and (< 0 value) (<= value 1073741824))))
   :hints (("Goal"
     :use ((:instance acl2::s14-m1-fixed-exp-read-is-positive-at-every-legal-index
              (acl2::i (max 0 (min 4096 (acl2::tp-read '(:a) ram (acl2::stories260k-fixed-rom) tape))))
              (acl2::ram ram) (acl2::tape tape))
           (:instance s14-original-lut-index-clamps-to-the-trained-table
              (x (acl2::tp-read '(:a) ram (acl2::stories260k-fixed-rom) tape))))
     :in-theory (union-theories '(acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices
            binary-append nth posp (:t acl2::tp-read)
            (:e nth) (:e zp) (:e binary-+) (:e equal) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-role-at-the-second-position-is-its-selected-payload-word
   (implies (and (consp roles) (consp (cdr roles)) (equal (cadr roles) :exp))
     (equal (nth 1 (s14-fast-role-values roles payload))
            (s14-fast-role-value :exp payload)))
   :hints (("Goal"
     :expand ((s14-fast-role-values roles payload) (s14-fast-role-values (cdr roles) payload)
              (:free (x) (nth 1 x)) (:free (x) (nth 0 x)))
     :in-theory (union-theories '(endp (:e endp) (:e zp) (:e binary-+) (:e equal)
         car-cons cdr-cons) (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-checked-exp-intake-puts-the-actual-fast-payload-in-its-source-domain
  (let ((payload (s14-fast-age-two-payload
                  (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
    (implies (and (equal rom (acl2::stories260k-fixed-rom))
                  (member-equal pc *s14-fast-certified-sites*)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
      (s14-physical-issue-source-domain pc payload)))
  :hints (("Goal"
    :cases ((equal (car (nth pc *s14-native-observer-roles*)) :lut))
    :use ((:instance s14-fast-catalog-has-the-selected-argument-roles
            (sites *s14-fast-certified-sites*))
          (:instance s14-single-argument-original-lut-reads-the-positive-trained-table
            (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-checked-issue-intake-matches-each-actual-original-argument-value (n 1))
          (:instance s14-exp-role-at-the-second-position-is-its-selected-payload-word
             (roles (cadr (nth pc *s14-native-observer-roles*)))
             (payload (s14-fast-age-two-payload
                        (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1))))))
    :in-theory (union-theories '(s14-fast-site-argument-roles-p (:e s14-fast-site-list-argument-roles-p)
          s14-issue-ordered-fetch-intake-p s14-physical-issue-source-domain
          s14-fast-role-value s14-role-name (:e assoc-equal)
          nth (:e zp) (:e binary-+) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fast-issue-numeric-provider-supplies-the-selected-engine-inputs
  (let* ((issue (s14-intake-age-two-state entry rx0 rx1))
         (env (s14-public-native-base 1 rx issue)))
    (implies (and (equal rom (acl2::stories260k-fixed-rom))
                  (member-equal pc *s14-fast-certified-sites*)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc '(29 37 38 39))
                    (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
      (and (s14-issue-selected-engine-data-p pc issue rx (acl2::tp-get :txn ref))
           (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1)
           (s14-physical-issue-source-domain pc (s14-fast-age-two-payload env)))))
  :hints (("Goal"
    :use (s14-all-50-fast-issues-have-the-original-shape-and-selected-word-widths
          s14-checked-exp-intake-puts-the-actual-fast-payload-in-its-source-domain
          s14-released-age-two-and-the-selected-fetch-tests-enable-the-base-guard
          (:instance s14-fast-catalog-has-the-selected-argument-roles
            (sites *s14-fast-certified-sites*))
          (:instance s14-sampled-known-b-extends-the-base-issue-guard
            (base (s14-fast-live-data-guard pc)) (need-b (member-equal pc '(29 37 38 39)))
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
    :in-theory (union-theories '(s14-issue-selected-engine-data-p s14-issue-short-selected-data-p
          s14-short-issue-live-guard s14-fast-writeback-data-guard s14-physical-issue-source-domain
          s14-fast-site-argument-roles-p (:e s14-fast-site-list-argument-roles-p)
          member-equal (:e equal) (:e car) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
