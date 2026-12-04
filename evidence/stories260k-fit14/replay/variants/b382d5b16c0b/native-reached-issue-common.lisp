(in-package "SV")

(include-book "native-issue-provider-join" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-arithmetic-controls" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/append" :dir :system))

(local
 (defthmd s14-tp-args-are-address-and-value-pairs
   (s14-short-issue-argument-list-p (acl2::tp-args operands bindings ram rom tape))
   :hints (("Goal" :induct (acl2::tp-args operands bindings ram rom tape)
     :in-theory (union-theories '(acl2::tp-args s14-short-issue-argument-list-p
           (:e equal) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-issue-shape-is-closed-under-append
   (implies (and (s14-short-issue-argument-list-p left)
                 (s14-short-issue-argument-list-p right))
     (s14-short-issue-argument-list-p (append left right)))
   :hints (("Goal" :induct (s14-short-issue-argument-list-p left)
     :in-theory (union-theories '(s14-short-issue-argument-list-p binary-append
          (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))))))

(defthmd s14-original-transaction-has-the-literal-issue-argument-shape
  (s14-short-issue-argument-list-p (cadr (acl2::tp-transaction decoded ram rom tape)))
  :hints (("Goal"
    :use ((:instance s14-tp-args-are-address-and-value-pairs
            (operands (cddar decoded)) (bindings (cadr decoded))))
    :in-theory (union-theories '(acl2::tp-transaction s14-issue-shape-is-closed-under-append
          s14-short-issue-argument-list-p (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-checked-issue-intake-supplies-the-actual-original-argument-shape
  (implies (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
    (s14-short-issue-argument-list-p (cadr (acl2::tp-get :txn ref))))
  :hints (("Goal"
    :use ((:instance s14-original-transaction-has-the-literal-issue-argument-shape
            (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p)
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-checked-issue-intake-matches-each-actual-original-argument-value
  (let* ((env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))
         (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
      (equal (nth n (s14-fast-role-values roles (s14-fast-age-two-payload env)))
             (cadr (nth n (cadr (acl2::tp-get :txn ref)))))))
  :hints (("Goal"
    :use ((:instance s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
            (prior entry) (rx2 rx) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-intake-argument-value-at-position (args (cadr (acl2::tp-get :txn ref)))))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-checked-issue-intake-supplies-the-released-age-two-view
  (implies (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
    (and (bitp rx)
         (m5d-vg-uncancelled (s14-intake-age-two-state entry rx0 rx1) rx)
         (equal (m5d-vg-cursor-view (s14-intake-age-two-state entry rx0 rx1))
                (list 1 0 pc 2 i j k ell pos limit))
         (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))))
  :hints (("Goal"
    :use ((:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
            (prior entry) (rx2 rx)))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p s14-intake-transaction-prefix-p)
        (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthmd s14-released-issue-domain-gives-a-natural-pc
   (implies (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))
     (natp pc))
   :hints (("Goal"
     :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p natp
          nth (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-issue-test-list-is-enabled-when-its-head-and-tail-pass
   (implies (and (equal (svex-eval test env) 1)
                 (s14-reached-arithmetic-tests-pass-p tests env))
     (s14-reached-arithmetic-tests-pass-p (cons test tests) env))
   :hints (("Goal"
     :expand ((s14-reached-arithmetic-tests-pass-p (cons test tests) env))
     :in-theory (union-theories '((:e endp) car-cons cdr-cons) (theory 'minimal-theory))))))

(defthmd s14-released-age-two-and-the-selected-fetch-tests-enable-the-base-guard
  (b* ((issue (s14-intake-age-two-state entry rx0 rx1))
       (env (s14-public-native-base 1 rx issue))
       (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (and (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-reached-arithmetic-tests-pass-p (s14-fast-ready-terms roles) env))
      (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)))
  :hints (("Goal"
    :use (s14-checked-issue-intake-supplies-the-released-age-two-view
          s14-released-issue-domain-gives-a-natural-pc
          (:instance s14-issue-test-list-is-enabled-when-its-head-and-tail-pass
            (test (s14-arithmetic-live-at pc 2))
            (tests (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))))
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1))))
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
            (prior (s14-intake-age-two-state entry rx0 rx1)) (age 2))
          (:instance s14-reached-arithmetic-successful-tests-enable-the-guard
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))
            (tests (cons (s14-arithmetic-live-at pc 2)
                     (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))))))
    :in-theory (union-theories '(s14-fast-live-data-guard (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-sampled-known-b-extends-the-base-issue-guard
  (implies (and (equal (svex-eval base env) 1)
                (implies need-b (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
    (equal (svex-eval (s14-arithmetic-and
             (list base (if need-b (s14-arithmetic-known-word (s14-arithmetic-source-word "b")) 1))) env)
           1))
  :hints (("Goal"
    :cases (need-b)
    :use ((:instance s14-reached-arithmetic-successful-tests-enable-the-guard
            (tests (list base (if need-b (s14-arithmetic-known-word (s14-arithmetic-source-word "b")) 1)))))
    :in-theory (union-theories '(s14-reached-arithmetic-tests-pass-p s14-arithmetic-eval-known-word
          svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))
