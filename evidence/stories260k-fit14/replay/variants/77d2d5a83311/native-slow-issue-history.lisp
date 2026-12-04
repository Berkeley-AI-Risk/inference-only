(in-package "SV")

(include-book "native-slow-issue-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-phases" :dir :fit14-slow-issue-effects
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defun s14-slow-issue-observer-class-checks (sites rootp)
   (if (endp sites) t
     (and (equal (s14-ordinary-approved-engine (car sites)) (if rootp :root :divider))
          (equal (s14-issue-fitted-code (car sites)) (if rootp :isqrt :div))
          (s14-slow-issue-observer-class-checks (cdr sites) rootp)))))

(local
 (defthmd s14-slow-issue-class-check-for-one-of-the-sites
   (implies (and (member-equal pc sites) (s14-slow-issue-observer-class-checks sites rootp))
     (and (equal (s14-ordinary-approved-engine pc) (if rootp :root :divider))
          (equal (s14-issue-fitted-code pc) (if rootp :isqrt :div))))
   :hints (("Goal" :induct (s14-slow-issue-observer-class-checks sites rootp)
     :in-theory (union-theories '(s14-slow-issue-observer-class-checks member-equal endp
                   (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory))))))

(local
 (defthmd s14-slow-issue-observer-class-and-code-select-the-original-operation
   (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*)))
     (and (equal (s14-ordinary-approved-engine pc) (if rootp :root :divider))
          (equal (s14-issue-fitted-code pc) (if rootp :isqrt :div))))
   :hints (("Goal"
     :cases ((equal rootp t))
     :use ((:instance s14-slow-issue-class-check-for-one-of-the-sites
                     (sites (if rootp *s14-root-sites* *s14-div-sites*))))
     :in-theory (union-theories '(booleanp (:e equal) (:e s14-slow-issue-observer-class-checks))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-slow-issue-checked-contacts-include-the-ready-comparisons
   (implies (s14-slow-issue-pairs-agree (s14-slow-issue-comparisons rootp) env)
     (s14-slow-issue-pairs-agree (s14-slow-issue-ready-comparisons rootp) env))
   :hints (("Goal"
     :in-theory (union-theories '(s14-slow-issue-comparisons s14-slow-issue-comparison-append)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-slow-issue-launch-samples-the-ready-and-idle-selected-engine
   (let ((env (s14-public-native-base 1 rx prior)))
     (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                   (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
       (s14-phase-slow-ready-p pc prior rx)))
   :hints (("Goal"
     :cases ((equal rootp t))
     :use (s14-slow-issue-observer-class-and-code-select-the-original-operation
           (:instance s14-slow-issue-all-fitted-comparisons-agree-on-the-launch
                      (env (s14-public-native-base 1 rx prior)))
           (:instance s14-slow-issue-checked-contacts-include-the-ready-comparisons
                      (env (s14-public-native-base 1 rx prior)))
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
                      (rst 1) (wire (s14-ordinary-engine-wire (if rootp :root :divider)))))
     :in-theory (union-theories '(booleanp s14-slow-issue-checked-site-p s14-phase-slow-ready-p
                 s14-slow-issue-pairs-agree s14-slow-issue-ready-comparisons
                 s14-event-routed-eval-int (:e s14-ordinary-engine-wire) (:e svex-lookup)
                 (:e s14-machine-tables) (:e car) (:e cdr) (:e endp) (:e member-equal) (:e member-eq)
                 (:e equal) (:e integerp) car-cons cdr-cons)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defund s14-slow-issue-intake-ready-p (entry rx0 rx1 rx2 pc i j k ell pos limit rootp rom ref)
  (let* ((issue (s14-intake-age-two-state entry rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (args (cadr (acl2::tp-get :txn ref))))
    (and (booleanp rootp)
         (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
         (s14-slow-issue-cursor-aligned-p pc i j k ell pos limit rom ref)
         (s14-intake-transaction-prefix-p entry rx0 rx1 rx2 pc i j k ell pos limit
           (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))
         (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
         (s14-reached-iterative-idle-p rootp issue)
         (s14-slow-issue-original-input-domain-p rootp (cadar args) (cadadr args))
         (or rootp (s14-slow-issue-selected-denominator-positive-p issue rx2)))))

(defthmd s14-slow-issue-the-age-two-prefix-qualifies-the-real-fitted-launch
  (let* ((prior (s14-intake-age-two-state entry rx0 rx1))
         (env (s14-public-native-base 1 rx2 prior)))
    (implies (s14-slow-issue-intake-ready-p entry rx0 rx1 rx2 pc i j k ell pos limit rootp rom ref)
      (and (bitp rx2)
           (equal (m5d-vg-cursor-view prior) (list 1 0 pc 2 i j k ell pos limit))
           (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1)
           (s14-phase-slow-ready-p pc prior rx2))))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use (s14-slow-issue-all-twenty-sites-use-their-original-instruction-template
          s14-slow-issue-age-two-native-source-words-encode-the-literal-transaction
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view (prior entry))
          (:instance s14-slow-issue-request-values-have-the-fitted-input-widths
            (a (cadar (cadr (acl2::tp-get :txn ref)))) (b (cadadr (cadr (acl2::tp-get :txn ref))))
            (x (svex-eval (s14-iterative-request-numerator)
                      (s14-public-native-base 1 rx2 (s14-intake-age-two-state entry rx0 rx1))))
            (d (svex-eval (s14-iterative-request-denominator)
                      (s14-public-native-base 1 rx2 (s14-intake-age-two-state entry rx0 rx1)))))
          (:instance s14-reached-iterative-phase-guard-from-cursor-and-local-words
                     (prior (s14-intake-age-two-state entry rx0 rx1)) (rx rx2) (age 2) (phase :launch))
          (:instance s14-slow-issue-launch-samples-the-ready-and-idle-selected-engine
                     (prior (s14-intake-age-two-state entry rx0 rx1)) (rx rx2)))
    :in-theory (union-theories '(booleanp s14-slow-issue-intake-ready-p s14-slow-issue-checked-site-p
                  s14-slow-issue-original-input-domain-p
                  s14-intake-transaction-prefix-p s14-slow-issue-selected-denominator-positive-p
                  (:e natp) (:e equal) (:e car) (:e cdr))
                (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(defthmd s14-fit14-twenty-slow-issue-sites-check-and-consume-the-literal-m1-transaction
  (let* ((prior (s14-intake-age-two-state entry rx0 rx1))
         (pre (s14-public-native-pre prior 1 rx2))
         (post (s14-public-native-post prior 1 rx2))
         (tx (acl2::tp-get :txn ref))
         (args (cadr tx))
         (class (s14-ordinary-approved-engine pc))
         (op (s14-issue-fitted-code pc)))
    (implies (s14-slow-issue-intake-ready-p entry rx0 rx1 rx2 pc i j k ell pos limit rootp rom ref)
      (and (equal (s14-native-issued-arguments class op args pre post) args)
           (not (s14-native-issue-differences class op args pre post))
           (equal (s14-issue-consumed-code class op pre) (car tx)))))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use (s14-slow-issue-age-two-native-source-words-encode-the-literal-transaction
          s14-slow-issue-literal-transaction-supplies-op-and-argument-shape
          s14-slow-issue-the-age-two-prefix-qualifies-the-real-fitted-launch
          s14-slow-issue-observer-class-and-code-select-the-original-operation
          (:instance s14-slow-issue-fitted-payload-checks-and-consumed-operands-are-exact
             (prior (s14-intake-age-two-state entry rx0 rx1)) (rx rx2)
             (a-address (caar (cadr (acl2::tp-get :txn ref))))
             (a (cadar (cadr (acl2::tp-get :txn ref))))
             (b-address (caadr (cadr (acl2::tp-get :txn ref))))
             (b (cadadr (cadr (acl2::tp-get :txn ref))))))
    :in-theory (union-theories '(booleanp s14-slow-issue-intake-ready-p
                  s14-issue-consumed-code (:e equal) (:e member-equal) (:e member-eq) (:e car) (:e cdr)
                  car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(defthmd s14-fit14-twenty-slow-issue-sites-supply-v2-history-issue-readiness
  (let* ((prior (s14-intake-age-two-state entry rx0 rx1))
         (pre (s14-public-native-pre prior 1 rx2))
         (tx (acl2::tp-get :txn ref)))
    (implies (and (s14-slow-issue-intake-ready-p entry rx0 rx1 rx2 pc i j k ell pos limit rootp rom ref)
                  (equal (s14-issue-previous-fetch-arguments pc pre ghost) (cadr tx))
                  (equal (s14-issue-destination-address-from-the-port pc pre) (nth 2 tx)))
      (s14-effect-history-issue-ready prior rx2 ghost ref)))
  :hints (("Goal"
    :use (s14-slow-issue-the-age-two-prefix-qualifies-the-real-fitted-launch
          s14-fit14-twenty-slow-issue-sites-check-and-consume-the-literal-m1-transaction)
    :in-theory (union-theories '(s14-effect-history-issue-ready nth (:e nth) (:e car) (:e cdr)
                  (:e nfix) (:e zp) (:e binary-+) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
