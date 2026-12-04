; Use the same fitted loop index for immediate operands and the ISSUE observer.
(in-package "SV")

(include-book "native-intake-immediates" :dir :fit14-issue :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-special-fetch-v2" :dir :fit14-issue-special :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-v2-immediate-index-term-measures-the-cursor
   (equal (svex-eval (s14-intake-i-prior-term) env) (nth 4 (m5d-vg-cursor-view env)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-intake-i-prior-term m5d-vg-cursor-view s14-public-read-fields
           nth (:e nth) (:e zp) (:e binary-+) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-v2-actual-immediate-index-is-the-binary-arithmetic-contact
   (equal (svex-eval (s14-arithmetic-source-word "i") (s14-public-native-base 1 rx prior))
          (nth 4 (m5d-vg-cursor-view prior)))
   :hints (("Goal"
     :use ((:instance s14-v2-immediate-index-term-measures-the-cursor
              (env (s14-public-native-base 1 rx prior)))
           (:instance svex-rewrite-top-correct (x (s14-intake-i-prior-term))
              (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1)))
     :in-theory (union-theories '((:e s14-arithmetic-source-word) (:e s14-intake-i-prior-term)
           (:e svex-rewrite-top) (:e nth) (:e equal)) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-v2-encoded-immediate-is-an-integer
   (integerp (loghead 64 word))
   :hints (("Goal" :in-theory (enable loghead)))))

(local
 (defthmd s14-v2-loop-index-immediate-is-an-integer
   (implies (unsigned-byte-p 9 index)
     (integerp (svex-eval (s14-operand-expression 'acl2::i) (list (cons "ii" index)))))
   :hints (("Goal"
     :use ((:instance s14-pc-immediate-uses-the-unsigned-loop-coordinate
              (i index) (pins (list (cons "ii" index)))))
     :in-theory (e/d (svex-env-lookup svex-env-boundp hons-get hons-assoc-equal
                      svar-fix svar-p 4vec-fix 4vec-p s14-v2-encoded-immediate-is-an-integer)
                     (s14-operand-expression svex-eval loghead))
     :do-not-induct t))))

(defthmd s14-v2-original-immediate-value-qualifies-both-issue-consumers
  (b* ((issue (s14-intake-age-two-state entry r0 r1))
       (i (nth 4 (m5d-vg-cursor-view issue)))
       (pre (s14-public-native-pre issue 1 rx))
       (role (s14-delivery-role operand))
       (argument (list :immediate (acl2::tp-index operand (s14-entry-locals i j k ell pos))))
       (env (s14-public-native-base 1 rx issue)))
    (implies (and (s14-fitted-owner-inputs-known issue 1 rx)
                  (unsigned-byte-p 9 i)
                  (or (signed-byte-p 64 operand) (eq operand 'acl2::i)))
      (and (s14-fetch-history-intake-contacts-p (list role) (list argument) reads0 entry r0 r1 rx)
           (s14-short-issue-held-source-p role addresses pre (s14-fast-age-two-payload env)))))
  :hints (("Goal"
    :cases ((eq operand 'acl2::i))
    :use ((:instance s14-v2-actual-immediate-index-is-the-binary-arithmetic-contact
              (prior (s14-intake-age-two-state entry r0 r1)))
          (:instance s14-intake-i-is-the-original-age-two-coordinate
              (prior (s14-intake-age-two-state entry r0 r1)))
          (:instance s14-intake-immediate-role-reads-original-literal-or-loop-index
              (prior (s14-intake-age-two-state entry r0 r1)) (arg operand))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field
              (prior (s14-intake-age-two-state entry r0 r1)) (key :i))
          (:instance s14-arithmetic-eval-known-word (term (s14-arithmetic-source-word "i"))
              (env (s14-public-native-base 1 rx (s14-intake-age-two-state entry r0 r1))))
          (:instance s14-v2-loop-index-immediate-is-an-integer
              (index (nth 4 (m5d-vg-cursor-view (s14-intake-age-two-state entry r0 r1)))))
          (:instance s14-matched-source-wire-delivers-the-untruncated-logical-word
              (arg operand) (pins (list (cons "ii" (nth 4 (m5d-vg-cursor-view
                 (s14-intake-age-two-state entry r0 r1))))))
              (locals (s14-entry-locals (nth 4 (m5d-vg-cursor-view
                         (s14-intake-age-two-state entry r0 r1))) j k ell pos))))
    :in-theory (union-theories '(s14-fetch-history-intake-contacts-p s14-short-issue-held-source-p
          s14-delivery-role s14-role-name s14-fast-source-ready s14-port-carries-source-p s14-source-value
          s14-snapshot-classify-strobes s14-entry-locals acl2::tp-index acl2::tp-get
          unsigned-byte-p signed-byte-p integer-range-p natp acl2::loghead-identity member-equal
          s14-v2-encoded-immediate-is-an-integer
          (:e s14-operand-expression) (:e s14-effect-coordinate-index) (:e strip-cars)
          (:e assoc-equal) (:e svex-vars) (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted
          (:e consp) (:e nth) (:e equal) (:e endp) (:e integerp) (:e <) (:e expt)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
