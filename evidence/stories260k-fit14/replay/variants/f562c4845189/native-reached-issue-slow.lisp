(in-package "SV")

(include-book "native-reached-issue-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-divider-request" :dir :fit14-health
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-slow-issue-template-op-and-selected-first-role
   (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
     (and (not (member-equal pc *s14-short-issue-sites*))
          (consp (cadr (nth pc *s14-native-observer-roles*)))
          (equal (car (nth pc *s14-pc-insns*))
                 (if (member-equal pc *s14-root-sites*) :isqrt :div))
          (equal (s14-iterative-root-site-p pc)
                 (if (member-equal pc *s14-root-sites*) t nil))))
   :hints (("Goal" :in-theory (union-theories '(s14-iterative-root-site-p member-equal
          (:e member-equal) (:e binary-append) (:e endp) (:e nth) (:e equal)
          (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-divide-template-denominator-is-its-original-second-argument
   (implies (member-equal pc *s14-div-sites*)
     (equal (s14-divider-template-denominator pc (s14-entry-locals i j k ell pos) ram rom tape)
       (cadadr (cadr (acl2::tp-transaction
                        (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape)))))
   :hints (("Goal"
     :use s14-slow-issue-template-op-and-selected-first-role
     :in-theory (union-theories '(s14-divider-template-denominator s14-selected-entry-decoded-op
           acl2::tp-transaction (:e binary-append) member-equal (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-root-issue-uses-the-single-original-den-cell
   (implies (member-equal pc *s14-root-sites*)
     (equal (cadar (cadr (acl2::tp-transaction
                         (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape)))
            (acl2::tp-read '(:den) ram rom tape)))
   :hints (("Goal"
     :in-theory (e/d (s14-selected-entry-decoded-op member-equal acl2::tp-transaction
                       acl2::tp-args acl2::tp-address acl2::tp-indices)
                      (acl2::tp-read acl2::tp-index acl2::tp-value s14-entry-locals))
     :do-not-induct t))))

(local
 (defthm s14-root-issue-coordinate-selects-the-certified-radicand-stage
   (implies (and (member-equal pc *s14-root-sites*)
                 (acl2::m5d-live-coordinate-p pc 2 i j k ell pos limit))
     (and (member-equal pc '(5 62 93)) (natp ell) (natp pos) (< pos 128)
          (implies (equal pc 93) (equal ell 0))
          (equal (acl2::m5d-pc-index pc ell pos i j k)
                 (acl2::m5d-pc-index pc ell pos 0 0 0))))
   :rule-classes nil
   :hints (("Goal" :cases ((equal pc 5) (equal pc 62) (equal pc 93))
     :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
          acl2::m5d-pc-index acl2::m5d-flat-index acl2::m5d-pc-dim acl2::m5d-source-block
          acl2::m5d-within-block acl2::m5d-body-width acl2::m5d-layout
          acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region
          acl2::tp-layer acl2::tp-head acl2::tp-rms acl2::tp-project acl2::tp-rope
          acl2::tp-attend acl2::tp-block nth nthcdr)
        (acl2::m5d-pc-slot))
     :do-not-induct t))))

(defthmd s14-reached-root-issue-has-the-original-unsigned45-radicand
  (implies (and (member-equal pc *s14-root-sites*)
                (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref))
    (unsigned-byte-p 45 (cadar (cadr (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :use (s14-reached-issue-transaction-is-the-canonical-fitted-prefix-transaction
          s14-root-issue-coordinate-selects-the-certified-radicand-stage
          (:instance acl2::m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock
            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::tape (acl2::tp-get :tape ref)))
          (:instance s14-root-issue-uses-the-single-original-den-cell
            (ram (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k)
                   ell pos rom (acl2::tp-get :tape ref)))
            (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-issue-reference-at-reached-site-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-divider-issue-has-the-original-positive-unsigned64-denominator
  (implies (and (member-equal pc *s14-div-sites*)
                (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
                (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
    (and (posp (cadadr (cadr (acl2::tp-get :txn ref))))
         (unsigned-byte-p 64 (cadadr (cadr (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :use (s14-reached-issue-transaction-is-the-canonical-fitted-prefix-transaction
          s14-checked-issue-intake-supplies-the-released-age-two-view
          (:instance s14-all-reached-divider-templates-have-positive-64-bit-denominators
            (age 2) (tape (acl2::tp-get :tape ref)))
          (:instance s14-divide-template-denominator-is-its-original-second-argument
            (ram (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k)
                   ell pos rom (acl2::tp-get :tape ref)))
            (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-issue-reference-at-reached-site-p s14-reached-operand-coordinate-ram)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-slow-issue-first-argument-position (equal (nth 0 x) (car x))
   :hints (("Goal" :expand ((nth 0 x))))))

(defthmd s14-all-20-slow-issues-have-the-original-shape-and-numeric-domain
  (let ((args (cadr (acl2::tp-get :txn ref))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
      (and (s14-short-issue-argument-list-p args)
           (s14-slow-issue-original-input-domain-p (s14-iterative-root-site-p pc)
               (cadar args) (cadadr args))
           (implies (member-equal pc *s14-div-sites*) (posp (cadadr args))))))
  :hints (("Goal"
    :cases ((member-equal pc *s14-root-sites*))
    :use (s14-reached-root-issue-has-the-original-unsigned45-radicand
          s14-reached-divider-issue-has-the-original-positive-unsigned64-denominator
          s14-checked-issue-intake-supplies-the-actual-original-argument-shape
          s14-slow-issue-template-op-and-selected-first-role
          (:instance s14-first-three-selected-issue-words-have-their-decoded-widths
            (roles (cadr (nth pc *s14-native-observer-roles*)))
            (payload (s14-fast-age-two-payload
                       (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1)))))
          (:instance s14-checked-issue-intake-matches-each-actual-original-argument-value (n 0)))
    :in-theory (union-theories '(s14-slow-issue-original-input-domain-p
          s14-slow-issue-first-argument-position member-equal (:e signed-byte-p)
          (:e binary-append) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-slow-issue-class-selects-root-or-divider
   (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
     (iff (not (member-equal pc *s14-root-sites*))
          (member-equal pc *s14-div-sites*)))
   :hints (("Goal" :in-theory (union-theories '(member-equal (:e binary-append) (:e equal) (:e endp)
         car-cons cdr-cons) (theory 'minimal-theory))))))

(defthmd s14-slow-issue-numeric-provider-supplies-the-selected-engine-inputs
  (b* ((issue (s14-intake-age-two-state entry rx0 rx1))
       (env (s14-public-native-base 1 rx issue))
       (rootp (s14-iterative-root-site-p pc))
       (args (cadr (acl2::tp-get :txn ref))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc *s14-intake-iterative-sites-using-retained-b*)
                    (integerp (svex-eval (s14-arithmetic-source-word "b") env)))
                  (s14-reached-iterative-idle-p rootp issue))
      (and (s14-issue-selected-engine-data-p pc issue rx (acl2::tp-get :txn ref))
           (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
           (s14-slow-issue-original-input-domain-p rootp (cadar args) (cadadr args))
           (implies (not rootp)
             (and (equal (svex-eval (s14-iterative-request-denominator) env) (cadadr args))
                  (posp (cadadr args)))))))
  :hints (("Goal"
    :cases ((member-equal pc *s14-root-sites*))
    :use (s14-all-20-slow-issues-have-the-original-shape-and-numeric-domain
          s14-released-age-two-and-the-selected-fetch-tests-enable-the-base-guard
          s14-slow-issue-template-op-and-selected-first-role
          s14-fitted-divider-request-denominator-is-the-writeback-sampled-operand
          s14-slow-issue-class-selects-root-or-divider
          (:instance s14-sampled-known-b-extends-the-base-issue-guard
            (base (s14-fast-live-data-guard pc))
            (need-b (member-equal pc *s14-intake-iterative-sites-using-retained-b*))
            (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry rx0 rx1))))
          (:instance s14-divider-intake-delivers-the-encoded-original-denominator
            (prior entry) (rx2 rx) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-divide-template-denominator-is-its-original-second-argument
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance acl2::loghead-identity
            (acl2::size 64) (acl2::i (cadadr (cadr (acl2::tp-get :txn ref))))))
    :in-theory (union-theories '(s14-issue-selected-engine-data-p s14-issue-slow-selected-data-p
          s14-slow-issue-selected-denominator-positive-p s14-intake-iterative-live-data-guard
          s14-issue-ordered-fetch-intake-p s14-slow-issue-original-input-domain-p
          s14-selected-entry-decoded-op
          (:e binary-append) (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-slow-issue-retains-the-original-decomposed-args
  (b* ((decoded (s14-selected-entry-decoded-op pc i j k ell pos))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
      (equal (cadr (acl2::tp-get :txn ref))
             (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))))
  :hints (("Goal"
    :cases ((member-equal pc *s14-root-sites*))
    :use s14-slow-issue-template-op-and-selected-first-role
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p
          s14-selected-entry-decoded-op acl2::tp-transaction
          (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
