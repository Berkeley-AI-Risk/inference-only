; Discharge the terminal winner contact premise from the checked PC102 intake.
(in-package "SV")

(include-book "native-joint-winner-contacts" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-issue-from-intake" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-issue-origin" :dir :fit14-winner-origin
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-winner-issue-data" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-winner-intake-width" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local
 (defthmd s14-final-winner-intake-template-selects-the-original-arguments
   (let* ((ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
          (decoded (list (nth 102 *s14-pc-insns*) (s14-entry-locals 511 0 0 ell pos))))
     (equal (cadr (acl2::tp-transaction decoded ram rom tape))
            (list (list '(:logit 511) (acl2::tp-read '(:logit 511) ram rom tape))
                  (list '(:best) (acl2::tp-read '(:best) ram rom tape))
                  '(:immediate 511) (list '(:winner) (s14-m1-retained-winner ref rom)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-entry-locals acl2::tp-transaction acl2::tp-args
          acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get
          s14-m1-retained-winner pairlis$ assoc-equal
          (:e nth) (:e equal) (:e consp) (:e endp) (:e assoc-equal)
          (:e nfix) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-final-pc102-checked-intake-supplies-the-retained-arguments-and-ready-tests
  (b* ((issue (s14-intake-age-two-state entry rx0 rx1))
       (pins (list 1 rx2))
       (env (s14-public-native-base 1 rx2 issue))
       (roles (cadr (nth 102 *s14-native-observer-roles*)))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (args (cadr (acl2::tp-get :txn ref))))
    (implies (and (s14-intake-transaction-prefix-p entry rx0 rx1 rx2
                    102 511 0 0 ell pos limit ram rom tape)
                  (s14-joint-service-agrees rom issue phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal (s14-terminal-window-rank (m5d-vg-cursor-view issue)) 0)
           (equal (s14-fast-role-values roles (s14-fast-age-two-payload env))
                  (s14-intake-argument-values args))
           (s14-reached-arithmetic-tests-pass-p (s14-fast-ready-terms roles) env)
           (equal (svex-eval (s14-fast-live-data-guard 102) env) 1))))
  :hints (("Goal"
    :use ((:instance s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
            (prior entry) (pc 102) (i 511) (j 0) (k 0)
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
            (prior entry) (pc 102) (i 511) (j 0) (k 0))
          (:instance s14-literal-two-fetch-intake-supplies-the-base-issue-data-guard
            (prior entry) (pc 102) (i 511) (j 0) (k 0)
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-final-pc102-age-two-retains-the-original-winner-issue
            (prior (s14-intake-age-two-state entry rx0 rx1)) (pins (list 1 rx2)))
          s14-final-winner-intake-template-selects-the-original-arguments
          (:instance s14-exact-intake-arguments-supply-all-selected-live-ready-tests
            (prior entry) (roles (cadr (nth 102 *s14-native-observer-roles*)))
            (args (cadr (acl2::tp-transaction
                    (list (nth 102 *s14-pc-insns*) (s14-entry-locals 511 0 0 ell pos))
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
            (reads0 (s14-intake-ordered-rows 102 entry rx0))
            (reads1 (s14-intake-ordered-rows 102 (s14-public-native-high entry 1 rx0) rx1))))
    :in-theory (union-theories '(s14-intake-transaction-prefix-p s14-terminal-window-rank
          nth (:e nth) (:e equal) (:e natp) (:e <) (:e binary-+) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-pc102-winner-role-layout-is-the-literal-four-operand-layout
   (equal (cadr (nth 102 *s14-native-observer-roles*))
          (list :logit :best (list :immediate (s14-operand-expression 'acl2::i)) :winner))
   :hints (("Goal" :in-theory (union-theories '((:e nth) (:e s14-operand-expression) (:e equal)
                 car-cons cdr-cons) (theory 'minimal-theory))))))

(local
 (defthmd s14-pc102-winner-ready-terms-are-the-four-physical-word-tests
   (equal (s14-fast-ready-terms (cadr (nth 102 *s14-native-observer-roles*)))
          (list (s14-arithmetic-known-word (s14-arithmetic-source-word "logit"))
                (s14-arithmetic-known-word (s14-arithmetic-source-word "best"))
                (s14-arithmetic-known-word (s14-arithmetic-source-word "i"))
                (s14-arithmetic-known-word (s14-arithmetic-source-word "winner"))))
   :hints (("Goal" :use s14-pc102-winner-role-layout-is-the-literal-four-operand-layout
     :in-theory (union-theories '(s14-fast-ready-terms s14-fast-source-ready s14-role-name
          assoc-equal member-equal endp (:e assoc-equal) (:e nth) (:e s14-operand-expression)
          (:e svex-vars) (:e equal) (:e consp) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-pc102-winner-ready-terms-give-integer-contact-words
   (implies (s14-reached-arithmetic-tests-pass-p
              (s14-fast-ready-terms (cadr (nth 102 *s14-native-observer-roles*))) env)
     (and (integerp (svex-eval (s14-arithmetic-source-word "logit") env))
          (integerp (svex-eval (s14-arithmetic-source-word "best") env))
          (integerp (svex-eval (s14-arithmetic-source-word "i") env))
          (integerp (svex-eval (s14-arithmetic-source-word "winner") env))))
   :hints (("Goal" :use s14-pc102-winner-ready-terms-are-the-four-physical-word-tests
     :in-theory (union-theories '(s14-reached-arithmetic-tests-pass-p
          s14-arithmetic-eval-known-word endp (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-pc102-fitted-index-expression-keeps-the-nine-bit-pack-field
   (implies (unsigned-byte-p 9 word)
     (equal (logext 64 (svex-eval (s14-operand-expression 'acl2::i) (list (cons "ii" word))))
            word))
   :hints (("Goal"
     :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-concat
                  4vec 4vec->upper 4vec->lower 2vec->val 2vec-p
                  svex-env-lookup-of-cons (:e svar-fix)
                  bitops::logapp-of-j-0 acl2::loghead-identity acl2::logext-identity
                  (:e s14-operand-expression))
                 (logext loghead))
     :do-not-induct t))))

(local
 (defthmd s14-pc102-winner-pack-has-literal-signed-roles-and-index
   (let ((roles (cadr (nth 102 *s14-native-observer-roles*))))
     (implies (unsigned-byte-p 9 (s14-fast-source-word "i" payload))
       (equal (s14-fast-role-values roles payload)
              (list (logext 40 (s14-fast-source-word "logit" payload))
                    (logext 48 (s14-fast-source-word "best" payload))
                    (s14-fast-source-word "i" payload)
                    (logext 10 (s14-fast-source-word "winner" payload))))))
   :hints (("Goal"
     :use (s14-pc102-winner-role-layout-is-the-literal-four-operand-layout
           (:instance s14-pc102-fitted-index-expression-keeps-the-nine-bit-pack-field
             (word (s14-fast-source-word "i" payload))))
     :in-theory (union-theories '(s14-fast-role-values s14-fast-role-value s14-role-name
          assoc-equal endp (:e endp) (:e nth) (:e assoc-equal) (:e equal)
          (:e s14-operand-expression) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-pc102-winner-integer-low-nine-contacts-are-loghead
   (implies (integerp word)
     (equal (4vec-concat 9 word 0) (loghead 9 word)))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                  bitops::logapp-of-j-0)
                 (loghead))))))

(local
 (defthmd s14-pc102-fitted-index-is-already-a-nine-bit-contact
   (equal (svex-rewrite-top (s14-public-limit-term 9 (s14-arithmetic-source-word "i")))
          (svex-rewrite-top (s14-arithmetic-source-word "i")))
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-public-limit-term) (:e s14-arithmetic-source-word)
          (:e svex-rewrite-top) (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-pc102-nine-bit-term-evaluation
   (equal (svex-eval (svex-call 'concat (list 9 term 0)) env)
          (4vec-concat 9 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                    svex-kind svex-quote->val)))))

(local
 (defthmd s14-pc102-fitted-index-is-its-low-nine-bits
   (implies (integerp (svex-eval (s14-arithmetic-source-word "i") env))
     (equal (loghead 9 (svex-eval (s14-arithmetic-source-word "i") env))
            (svex-eval (s14-arithmetic-source-word "i") env)))
   :hints (("Goal"
     :use (s14-pc102-fitted-index-is-already-a-nine-bit-contact
           (:instance svex-rewrite-top-correct (x (s14-arithmetic-source-word "i")))
           (:instance svex-rewrite-top-correct
             (x (s14-public-limit-term 9 (s14-arithmetic-source-word "i"))))
           (:instance s14-pc102-winner-integer-low-nine-contacts-are-loghead
             (word (svex-eval (s14-arithmetic-source-word "i") env))))
     :in-theory (union-theories '(s14-public-limit-term s14-pc102-nine-bit-term-evaluation)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-pc102-decoded-list-identifies-each-winner-contact
   (implies (and (equal words (list a b c d))
                 (equal values (list (logext 40 a) (logext 48 b) c old))
                 (equal d (loghead 9 old))
                 (integerp a) (integerp b) (integerp c) (integerp d))
     (and (integer-listp words)
          (equal (logext 40 (nth 0 words)) (nth 0 values))
          (equal (logext 48 (nth 1 words)) (nth 1 values))
          (equal (nth 2 words) (nth 2 values))
          (equal (nth 3 words) (loghead 9 (nth 3 values)))))
   :hints (("Goal" :in-theory (enable nth integer-listp) :do-not-induct t))))

(local
 (defthmd s14-pc102-ready-pack-decodes-the-native-winner-contacts
   (b* ((env (s14-public-native-base 1 rx prior))
        (roles (cadr (nth 102 *s14-native-observer-roles*)))
        (payload (s14-fast-age-two-payload env))
        (words (s14-winner-native-issue-words prior 1 rx))
        (values (s14-fast-role-values roles payload)))
     (implies (s14-reached-arithmetic-tests-pass-p (s14-fast-ready-terms roles) env)
       (and (integer-listp words)
            (equal (logext 40 (nth 0 words)) (nth 0 values))
            (equal (logext 48 (nth 1 words)) (nth 1 values))
            (equal (nth 2 words) (nth 2 values))
            (equal (nth 3 words) (loghead 9 (nth 3 values))))))
   :hints (("Goal"
     :use ((:instance s14-pc102-winner-ready-terms-give-integer-contact-words
             (env (s14-public-native-base 1 rx prior)))
           (:instance s14-physical-winner-operands-are-the-age-two-intake-contacts (rst 1))
           (:instance s14-pc102-winner-pack-has-literal-signed-roles-and-index
             (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))
           (:instance s14-pc102-fitted-index-is-its-low-nine-bits (env (s14-public-native-base 1 rx prior)))
           (:instance s14-pc102-winner-integer-low-nine-contacts-are-loghead
             (word (svex-eval (s14-arithmetic-source-word "winner") (s14-public-native-base 1 rx prior))))
           (:instance s14-intake-packed-source-field-is-the-fitted-contact (env (s14-public-native-base 1 rx prior))
             (field "logit"))
           (:instance s14-intake-packed-source-field-is-the-fitted-contact (env (s14-public-native-base 1 rx prior))
             (field "best"))
           (:instance s14-intake-packed-source-field-is-the-fitted-contact (env (s14-public-native-base 1 rx prior))
             (field "i"))
           (:instance s14-intake-packed-source-field-is-the-fitted-contact (env (s14-public-native-base 1 rx prior))
             (field "winner"))
           (:instance s14-pc102-decoded-list-identifies-each-winner-contact
             (words (s14-winner-native-issue-words prior 1 rx))
             (values (s14-fast-role-values (cadr (nth 102 *s14-native-observer-roles*))
                       (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))
             (a (svex-eval (s14-arithmetic-source-word "logit") (s14-public-native-base 1 rx prior)))
             (b (svex-eval (s14-arithmetic-source-word "best") (s14-public-native-base 1 rx prior)))
             (c (svex-eval (s14-arithmetic-source-word "i") (s14-public-native-base 1 rx prior)))
             (d (loghead 9 (svex-eval (s14-arithmetic-source-word "winner") (s14-public-native-base 1 rx prior))))
             (old (logext 10 (svex-eval (s14-arithmetic-source-word "winner") (s14-public-native-base 1 rx prior)))))
           (:instance bitops::unsigned-byte-p-of-loghead (bitops::size 9) (bitops::size1 9)
             (bitops::i (svex-eval (s14-arithmetic-source-word "i") (s14-public-native-base 1 rx prior)))))
     :in-theory (union-theories '(s14-arithmetic-winner-issue-word-terms s14-delivery-packed-field-layout
          svexlist-eval s14-pc102-nine-bit-term-evaluation integer-listp nth
          bitops::cancel-loghead-under-logext bitops::cancel-logext-under-loghead bitops::loghead-of-loghead-2
          (:type-prescription acl2::loghead-type) ifix posp
          (:e nth) (:e assoc-equal) (:e svex-kind) (:e svex-quote->val)
          (:e equal) (:e consp) (:e zp) (:e binary-+) (:e nfix) (:e natp) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-final-pc102-aligned-issue-has-an-original-unsigned-nine-bit-winner
   (b* ((rom (acl2::stories260k-fixed-rom))
        (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
        (view (m5d-vg-cursor-view prior)))
     (implies (and (s14-joint-service-agrees rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (equal view (list 1 0 102 2 511 0 0 ell pos limit)))
       (unsigned-byte-p 9 (cadr (nth 3 (cadr (acl2::tp-get :txn ref)))))))
   :hints (("Goal"
     :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (rom (acl2::stories260k-fixed-rom))
             (ref (car (acl2::m5d-reference-cache-shadows-through history edge
                    (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
           (:instance acl2::m5d-reached-final-pc102-old-winner-is-an-unsigned-nine-bit-token
             (acl2::history history) (acl2::edge edge) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
     :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
           m5ds-cache-engine-invariant acl2::m5d-engine-valid
           nth (:e nth) (:e equal) (:e zp) (:e nfix) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-final-pc102-intake-discharges-the-winner-issue-contacts
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
       (issue (s14-intake-age-two-state entry rx0 rx1))
       (pins (list 1 rx2)))
    (implies (and (s14-intake-transaction-prefix-p entry rx0 rx1 rx2
                    102 511 0 0 ell pos limit (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))
                  (s14-joint-service-agrees rom issue phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (s14-winner-issue-contacts-match-the-retained-arguments-p pins issue ref)))
  :hints (("Goal"
    :use ((:instance s14-final-pc102-checked-intake-supplies-the-retained-arguments-and-ready-tests
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge
                   (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
            (prior entry) (pc 102) (i 511) (j 0) (k 0))
          (:instance s14-final-pc102-aligned-issue-has-an-original-unsigned-nine-bit-winner
            (prior (s14-intake-age-two-state entry rx0 rx1)) (pins (list 1 rx2)))
          (:instance s14-pc102-ready-pack-decodes-the-native-winner-contacts
            (prior (s14-intake-age-two-state entry rx0 rx1)) (rx rx2)))
    :in-theory (union-theories '(s14-winner-issue-contacts-match-the-retained-arguments-p
          s14-intake-transaction-prefix-p s14-intake-argument-value-at-position
          acl2::loghead-identity nth (:e nth) (:e zp) (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-final-pc102-intake-supplies-the-original-service-issue-data
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
       (issue (s14-intake-age-two-state entry rx0 rx1))
       (pins (list 1 rx2)))
    (implies (and (s14-intake-transaction-prefix-p entry rx0 rx1 rx2
                    102 511 0 0 ell pos limit (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))
                  (s14-joint-service-agrees rom issue phase ref))
      (s14-original-final-winner-issue-data-p pins rom issue ref)))
  :hints (("Goal"
    :use (s14-reached-final-pc102-intake-discharges-the-winner-issue-contacts
          (:instance s14-final-pc102-retained-issue-and-fitted-pins-supply-the-winner-window
            (pins (list 1 rx2)) (prior (s14-intake-age-two-state entry rx0 rx1))
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge
                   (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))
    :in-theory (union-theories '(s14-original-final-winner-issue-data-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
