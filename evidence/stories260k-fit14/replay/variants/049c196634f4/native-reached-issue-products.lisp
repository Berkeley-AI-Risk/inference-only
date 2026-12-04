(in-package "SV")

(include-book "native-reached-issue-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-product-clock-refutations" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defund s14-issue-product-row-p (pc)
   (let ((kind (s14-routed-product-kind pc)))
     (and (natp pc) (< pc 104)
          (member-equal kind '(:mul :mac :msub :weight))
          (member-equal (s14-issue-fitted-code pc) '(:mul :mac :msub))
          (not (eq (car (nth pc *s14-native-observer-roles*)) :lut))
          (iff (member-equal pc *s14-product-sites-using-retained-b*)
               (member-equal pc '(24 25 29 30 31 32 33 37 38 39)))
          (member-equal pc *s14-intake-product-sites*)
          (member-equal pc *s14-short-issue-sites*)
          (consp (cadr (nth pc *s14-native-observer-roles*)))
          (equal (s14-ordinary-approved-engine pc) (if (eq kind :weight) :trained :general))
          (equal (s14-issue-fitted-code pc) (s14-mapped-multiply-op kind))
          (equal (car (nth pc *s14-pc-insns*)) (s14-mapped-multiply-op kind))))))

(local
 (defun s14-issue-product-row-list-p (sites)
   (or (endp sites)
       (and (s14-issue-product-row-p (car sites))
            (s14-issue-product-row-list-p (cdr sites))))))

(local (assert-event (and (equal (len *s14-native-product-clock-sites*) 34)
                          (s14-issue-product-row-list-p *s14-native-product-clock-sites*))))

(local
 (defthmd s14-issue-product-catalog-selects-the-original-rows
   (implies (and (member-equal pc sites) (s14-issue-product-row-list-p sites))
            (s14-issue-product-row-p pc))
   :hints (("Goal" :induct (s14-issue-product-row-list-p sites)
     :in-theory (union-theories '(s14-issue-product-row-list-p member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defund s14-issue-product-transaction-words (op args)
  (list (cadar args) (cadadr args) (if (eq op :mul) 0 (cadr (nth 2 args)))))

(local
 (defthmd s14-product-issue-projection-is-the-original-argument-vector
   (implies (member-eq (caar decoded) '(:mul :mac :msub))
     (equal (s14-m1-multiply-source-words decoded ram rom tape)
            (s14-issue-product-transaction-words
              (caar decoded) (cadr (acl2::tp-transaction decoded ram rom tape)))))
   :hints (("Goal" :in-theory (union-theories '(s14-m1-multiply-source-words
                 s14-issue-product-transaction-words acl2::tp-transaction member-equal
                 (:e equal) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-product-txn-supplies-the-eleven-selected-model-widths
  (implies (and (member-equal pc *s14-native-product-clock-sites*)
                (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref))
    (s14-model-widths-for-selected-product pc
      (s14-issue-product-transaction-words
        (s14-issue-fitted-code pc) (cadr (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :use (s14-reached-issue-transaction-is-the-canonical-fitted-prefix-transaction
          (:instance s14-issue-product-catalog-selects-the-original-rows
            (sites *s14-native-product-clock-sites*))
          (:instance s14-every-reached-original-computational-prefix-discharges-the-fitted-product-width-domain
            (age 2) (tape (acl2::tp-get :tape ref)))
          (:instance s14-product-issue-projection-is-the-original-argument-vector
            (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
            (ram (acl2::m5d-computational-prefix-at-site pc
                    (acl2::m5d-pc-index pc ell pos i j k) ell pos rom (acl2::tp-get :tape ref)))
            (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-issue-product-row-p (:e s14-issue-product-row-list-p)
          s14-issue-reference-at-reached-site-p s14-selected-entry-decoded-op
          s14-mapped-multiply-op car-cons cdr-cons member-equal (:e equal) (:e endp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-product-issue-small-argument-positions
   (and (equal (nth 0 xs) (car xs)) (equal (nth 1 xs) (cadr xs)) (equal (nth 2 xs) (caddr xs)))
   :hints (("Goal" :expand ((:free (x) (nth 2 x)) (:free (x) (nth 1 x)) (:free (x) (nth 0 x)))))))

(local
 (defthmd s14-product-domain-and-accumulator-width-qualify-the-short-issue
   (let ((op (s14-mapped-multiply-op kind)))
     (implies (and (member-equal kind '(:mul :mac :msub :weight))
                   (s14-short-issue-argument-list-p args)
                   (signed-byte-p 64 (cadar args))
                   (s14-mapped-multiply-operands-fit kind (s14-issue-product-transaction-words op args)))
       (s14-short-issue-arguments-fit-p (if (eq kind :weight) :trained :general) op args)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-mapped-multiply-operands-fit
           s14-short-issue-arguments-fit-p s14-issue-value s14-issue-product-transaction-words
           s14-product-issue-small-argument-positions s14-mapped-multiply-op
           member-equal (:e equal) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-all-34-product-issues-supply-the-dsp-lanes-and-signed-accumulator
  (let* ((ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
         (args (cadr (acl2::tp-get :txn ref)))
         (decoded (s14-selected-entry-decoded-op pc i j k ell pos)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
      (and (s14-short-issue-arguments-fit-p (s14-ordinary-approved-engine pc)
                                           (s14-issue-fitted-code pc) args)
           (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc)
             (s14-m1-multiply-source-words decoded ram rom tape)))))
  :hints (("Goal"
    :use (s14-reached-product-txn-supplies-the-eleven-selected-model-widths
          s14-checked-issue-intake-supplies-the-actual-original-argument-shape
          (:instance s14-issue-product-catalog-selects-the-original-rows (sites *s14-native-product-clock-sites*))
          (:instance s14-intake-thirty-four-product-sites-supply-the-reached-writeback-operand-premise
            (prior entry) (rx2 rx) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-fast-age-two-payload-has-the-declared-width
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1))))
          (:instance s14-all-34-fitted-products-require-model-widths-on-only-eleven-sites
            (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
          (:instance s14-product-issue-projection-is-the-original-argument-vector
            (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-checked-issue-intake-matches-each-actual-original-argument-value (n 0))
          (:instance s14-first-three-selected-issue-words-have-their-decoded-widths
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (payload (s14-fast-age-two-payload
                       (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
          (:instance s14-product-domain-and-accumulator-width-qualify-the-short-issue
            (kind (s14-routed-product-kind pc)) (args (cadr (acl2::tp-get :txn ref)))))
    :in-theory (union-theories '(s14-issue-product-row-p (:e s14-issue-product-row-list-p)
          s14-product-range-template s14-issue-ordered-fetch-intake-p s14-selected-entry-decoded-op
          s14-mapped-multiply-op s14-product-issue-small-argument-positions
          nth (:e zp) (:e binary-+) (:e equal) (:e endp) member-equal car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-issue-product-tests-pass-after-adding-the-b-test
   (implies (and (s14-reached-arithmetic-tests-pass-p tests env)
                 (implies need-b (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
     (s14-reached-arithmetic-tests-pass-p
       (append tests (if need-b (list (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))) nil))
       env))
   :hints (("Goal" :induct (s14-reached-arithmetic-tests-pass-p tests env)
     :in-theory (union-theories '(s14-reached-arithmetic-tests-pass-p binary-append
         s14-arithmetic-eval-known-word (:e endp) (:e equal) endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-one-product-live-test-extends-the-sampled-source-tests
   (implies (and (equal (svex-eval live env) 1)
                 (s14-reached-arithmetic-tests-pass-p tests env))
     (s14-reached-arithmetic-tests-pass-p (cons live tests) env))
   :hints (("Goal" :expand ((s14-reached-arithmetic-tests-pass-p (cons live tests) env))
     :in-theory (union-theories '((:e endp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local
 (defthmd s14-passed-issue-tests-supply-the-sampled-product-guard
   (let ((tests (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))))
         (need-b (member-equal pc *s14-product-sites-using-retained-b*))
         (live (s14-arithmetic-live-at pc 2)))
     (implies (and (equal (svex-eval live env) 1)
                   (s14-reached-arithmetic-tests-pass-p tests env)
                   (implies need-b (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
       (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)))
   :hints (("Goal"
     :use ((:instance s14-issue-product-tests-pass-after-adding-the-b-test
             (tests (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))))
             (need-b (member-equal pc *s14-product-sites-using-retained-b*)))
           (:instance s14-one-product-live-test-extends-the-sampled-source-tests
             (live (s14-arithmetic-live-at pc 2))
             (tests (append (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))
                      (if (member-equal pc *s14-product-sites-using-retained-b*)
                          (list (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))) nil))))
           (:instance s14-reached-arithmetic-successful-tests-enable-the-guard
             (tests (cons (s14-arithmetic-live-at pc 2)
                       (append (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))
                         (if (member-equal pc *s14-product-sites-using-retained-b*)
                             (list (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))) nil))))))
     :in-theory (union-theories '(s14-native-product-phase-guard (:e equal) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-product-issue-numeric-provider-supplies-the-selected-engine-inputs
  (let* ((issue (s14-intake-age-two-state entry rx0 rx1))
         (env (s14-public-native-base 1 rx issue))
         (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-reached-arithmetic-tests-pass-p (s14-fast-ready-terms roles) env)
                  (implies (member-equal pc *s14-product-sites-using-retained-b*)
                    (integerp (svex-eval (s14-arithmetic-source-word "b") env))))
      (and (s14-issue-selected-engine-data-p pc issue rx (acl2::tp-get :txn ref))
           (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)
           (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc)
             (s14-m1-multiply-source-words (s14-selected-entry-decoded-op pc i j k ell pos)
               (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))
  :hints (("Goal"
    :use (s14-all-34-product-issues-supply-the-dsp-lanes-and-signed-accumulator
          s14-released-age-two-and-the-selected-fetch-tests-enable-the-base-guard
          s14-checked-issue-intake-supplies-the-released-age-two-view
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
            (prior (s14-intake-age-two-state entry rx0 rx1)) (age 2))
          (:instance s14-issue-product-catalog-selects-the-original-rows (sites *s14-native-product-clock-sites*))
          (:instance s14-sampled-known-b-extends-the-base-issue-guard
            (base (s14-fast-live-data-guard pc)) (need-b (member-equal pc '(24 25 29 30 31 32 33 37 38 39)))
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1))))
          (:instance s14-passed-issue-tests-supply-the-sampled-product-guard
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
    :in-theory (union-theories '(s14-short-issue-live-guard
          s14-issue-selected-engine-data-p s14-issue-short-selected-data-p
          s14-physical-issue-source-domain s14-issue-product-row-p (:e s14-issue-product-row-list-p)
          (:e natp) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
