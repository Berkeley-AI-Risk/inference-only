(in-package "SV")

(include-book "native-intake-iterative-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-product-windows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-writeback-coverage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun s14-intake-writeback-prior (entry r0 r1 r2 ticks holds)
  (let* ((issue (s14-intake-age-two-state entry r0 r1))
         (after-issue (s14-public-native-high issue 1 r2)))
    (s14-native-arithmetic-history
     (s14-native-arithmetic-history after-issue ticks) holds)))

(local
 (defthmd s14-intake-writeback-prefix-supplies-the-reached-issue-cursor
   (implies (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
     (s14-reached-short-cursor-state-p pc 2 i j k ell pos limit
       (s14-intake-age-two-state entry r0 r1)))
   :hints (("Goal"
     :use ((:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
                      (prior entry) (rx0 r0) (rx1 r1) (rx2 r2)))
     :in-theory (union-theories '(s14-intake-transaction-prefix-p s14-reached-short-cursor-state-p)
                               (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-intake-writeback-pre-is-the-actual-low-half-clock
   (equal (s14-public-native-pre prior 1 rx)
          (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
           mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-intake-certified-fast-sites-use-the-intake-catalog
   (implies (member-equal pc *s14-fast-certified-sites*)
     (member-equal pc *s14-simple-sites*))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal (:e equal) (:e endp) car-cons cdr-cons)
                               (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-intake-fast-writeback-is-the-original-word-on-the-real-age-seven-clock
  (b* ((issue (s14-intake-age-two-state entry r0 r1))
       (env (s14-public-native-base 1 r2 issue))
       (payload (s14-fast-age-two-payload env))
       (retire (s14-intake-writeback-prior entry r0 r1 r2 nil holds))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
       (txn (acl2::tp-transaction decoded ram rom tape)))
    (implies (and (member-equal pc *s14-fast-certified-sites*)
                  (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
                  (implies (equal (car (s14-progress-decode pc pos)) 2)
                    (s14-reached-short-exp-return-p issue r2))
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc '(29 37 38 39))
                    (s14-rotary-even-issue-supplies-retained-b-p pc even-prior even-edges even-rx issue))
                  (s14-physical-issue-source-domain pc payload)
                  (equal (len holds) 4)
                  (s14-reached-arithmetic-interval-p issue (cons r2 (append holds (list retire-rx)))))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre retire 1 retire-rx))
             (loghead 64 (nth 3 txn)))))
  :hints (("Goal"
    :use (s14-intake-writeback-prefix-supplies-the-reached-issue-cursor
          s14-intake-certified-fast-sites-use-the-intake-catalog
          (:instance s14-intake-fifty-fast-sites-supply-the-reached-writeback-operand-premise
                     (prior entry) (rx0 r0) (rx1 r1) (rx2 r2))
          (:instance s14-reached-50-fast-slots-deliver-the-original-transaction-at-age-seven
                     (prior (s14-intake-age-two-state entry r0 r1))
                     (issue-rx r2) (locals (s14-entry-locals i j k ell pos))))
    :in-theory (union-theories '(s14-intake-writeback-prior s14-intake-writeback-pre-is-the-actual-low-half-clock
                   s14-selected-entry-decoded-op s14-native-arithmetic-history (:e endp)
                   car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-intake-product-site-selects-the-mac-and-is-in-both-catalogs
   (implies (member-equal pc *s14-native-product-clock-sites*)
     (and (member-equal pc *s14-intake-product-sites*)
          (natp pc) (< pc 104) (s14-routed-product-kind pc)
          (equal (s14-scratch-output-operation pc) :product)))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal (:e equal) (:e endp) (:e natp) (:e <)
                                 (:e s14-routed-product-kind) (:e s14-scratch-output-operation)
                                 car-cons cdr-cons)
                               (theory 'minimal-theory))
     :do-not-induct t))))

; Keep the actual operand lanes and their widths, while allowing the original
; transaction to use the service's RAM and ROM rather than a generated prefix.
(local
 (defthmd s14-intake-product-pipeline-value-is-the-literal-m1-word
   (b* ((decoded (s14-selected-entry-decoded-op pc i j k ell pos))
        (args (s14-genuine-multiply-operands pc payload))
        (raw (s14-genuine-multiply-issue-pins pc payload))
        (captured (nth 3 (s14-routed-multiply-through-writeback pc raw nil 0 0 0 nil))))
     (implies (and (member-equal pc *s14-native-product-clock-sites*)
                   (unsigned-byte-p acl2::*s14-fast-payload-width* payload)
                   (equal args (s14-m1-multiply-source-words decoded ram rom tape))
                   (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc) args))
       (equal captured (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape))))))
   :hints (("Goal"
     :use (s14-intake-product-site-selects-the-mac-and-is-in-both-catalogs
           (:instance s14-fitted-total-multiply-from-genuine-issue-pins-through-age-seven
                      (old nil) (acc 0) (previous-product 0) (mac 0) (changing nil))
           (:instance s14-real-m1-multiply-transaction-value-on-the-fitted-destination-data-bus
                      (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
                      (old nil) (acc 0) (previous-product 0) (mac 0) (changing nil)
                      (other-simple 0) (other-quotient 0) (other-root 0))
           (:instance s14-all-104-pcs-select-the-exact-physical-output-word
                      (simple 0) (quo 0) (root 0)
                      (mac (nth 3 (s14-routed-multiply-through-writeback pc
                               (s14-genuine-multiply-issue-pins pc payload) nil 0 0 0 nil)))))
     :in-theory (union-theories '(s14-selected-entry-decoded-op s14-native-mac-word
                  bitops::loghead-of-loghead-2 (:type-prescription acl2::loghead-type)
                  (:e integerp) (:e nth) (:e zp) (:e binary-+) nth car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-intake-integer-masked-register-word-provides-its-known-field
   (implies (and (natp (caddr field))
                 (integerp (s14-scratch-base-register-word field prior)))
     (s14-scratch-stored-field-knownp field prior))
   :hints (("Goal"
     :use ((:instance s14-fitted-masked-word-is-binary-iff-the-low-width-is-binary
             (width (caddr field))
             (val (svex-env-lookup (s14-public-register-key (cadr field)) prior))))
     :in-theory (union-theories '(s14-scratch-stored-field-knownp s14-scratch-base-register-word)
                               (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-intake-known-mac-and-pc-select-the-real-writeback-word
   (implies (and (member-equal pc *s14-native-product-clock-sites*)
                 (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior) pc)
                 (integerp (s14-scratch-base-register-word *s14-native-product-mac* prior)))
     (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
            (s14-scratch-base-register-word *s14-native-product-mac* prior)))
   :hints (("Goal"
     :use (s14-intake-product-site-selects-the-mac-and-is-in-both-catalogs
           s14-only-the-prior-pc-and-chosen-arithmetic-register-need-known-bits-for-the-actual-result-bus
           (:instance s14-intake-integer-masked-register-word-provides-its-known-field
                      (field (s14-scratch-selected-pc-field)))
           (:instance s14-intake-integer-masked-register-word-provides-its-known-field
                      (field (s14-scratch-selected-register-field :product))))
     :in-theory (union-theories '(s14-intake-writeback-pre-is-the-actual-low-half-clock
                     s14-scratch-base-register-word (:e s14-scratch-selected-pc-field)
                     (:e s14-scratch-selected-register-field) (:e car) (:e cdr) (:e natp) natp)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-intake-product-writeback-is-the-original-word-on-the-real-age-seven-clock
  (b* ((issue (s14-intake-age-two-state entry r0 r1))
       (env (s14-public-native-base 1 r2 issue))
       (holds (list r3 r4 r5 r6))
       (retire (s14-intake-writeback-prior entry r0 r1 r2 nil holds))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
       (txn (acl2::tp-transaction decoded ram rom tape)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
                  (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)
                  (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc)
                     (s14-m1-multiply-source-words decoded ram rom tape))
                  (s14-reached-arithmetic-interval-p issue (list r2 r3 r4 r5 r6 retire-rx)))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre retire 1 retire-rx))
             (loghead 64 (nth 3 txn)))))
  :hints (("Goal"
    :use (s14-intake-writeback-prefix-supplies-the-reached-issue-cursor
          s14-intake-product-site-selects-the-mac-and-is-in-both-catalogs
          s14-reached-short-sites-contain-the-fast-and-product-classes
          (:instance s14-reached-product-site-does-not-issue-an-exp-request (age 2))
          (:instance s14-intake-thirty-four-product-sites-supply-the-reached-writeback-operand-premise
                     (prior entry) (rx0 r0) (rx1 r1) (rx2 r2))
          (:instance s14-fast-age-two-payload-has-the-declared-width
                     (env (s14-public-native-base 1 r2 (s14-intake-age-two-state entry r0 r1))))
          (:instance s14-reached-short-slot-derives-issue-interior-and-retire-controls
                     (prior (s14-intake-age-two-state entry r0 r1)) (issue-rx r2)
                     (holds (list r3 r4 r5 r6)))
          (:instance s14-reached-product-window-follows-from-selected-issue-and-native-cursor-history
                     (prior (s14-intake-age-two-state entry r0 r1)))
          (:instance s14-native-mac-at-age-seven-matches-the-routed-clock-pipeline
                     (prior (s14-intake-age-two-state entry r0 r1)))
          (:instance s14-intake-product-pipeline-value-is-the-literal-m1-word
                     (payload (s14-fast-age-two-payload
                               (s14-public-native-base 1 r2 (s14-intake-age-two-state entry r0 r1)))))
          (:instance s14-intake-known-mac-and-pc-select-the-real-writeback-word
                     (prior (s14-intake-writeback-prior entry r0 r1 r2 nil (list r3 r4 r5 r6)))
                     (rx retire-rx)))
    :in-theory (union-theories '(s14-intake-writeback-prior s14-selected-entry-decoded-op
                s14-native-product-issue-payload s14-reached-short-cursor-state-p
                s14-native-arithmetic-history s14-native-product-window-p
                binary-append len (:type-prescription acl2::loghead-type) (:e len)
                (:e cons) (:e endp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-intake-iterative-idle-state-supplies-the-two-idle-contacts
   (implies (s14-reached-iterative-idle-p rootp prior)
     (and (equal (s14-scratch-base-register-word (car (s14-iterative-writeback-fields rootp)) prior) 0)
          (equal (s14-iterative-valid-view rootp prior) 0)))
   :hints (("Goal"
    :cases (rootp)
    :in-theory (union-theories '(s14-reached-iterative-idle-p s14-iterative-prior-register-view
                      s14-read-prior-arithmetic-fields s14-iterative-writeback-fields (:e s14-iterative-writeback-fields)
                      nth (:e nth) (:e zp) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-intake-iterative-writeback-is-the-original-word-on-the-real-age-127-clock
  (b* ((rootp (s14-iterative-root-site-p pc))
       (issue (s14-intake-age-two-state entry r0 r1))
       (env (s14-public-native-base 1 r2 issue))
       (retire (s14-intake-writeback-prior entry r0 r1 r2 ticks holds))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
       (args (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))
       (txn (acl2::tp-transaction decoded ram rom tape)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
                  (s14-reached-iterative-idle-p rootp issue)
                  (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
                  (if rootp (unsigned-byte-p 45 (cadar args))
                    (and (signed-byte-p 64 (cadar args)) (unsigned-byte-p 64 (cadadr args)) (posp (cadadr args))))
                  (equal (len ticks) (if rootp 23 64))
                  (equal (len holds) (if rootp 101 60))
                  (s14-reached-arithmetic-interval-p issue
                      (cons r2 (append ticks (append holds (list retire-rx))))))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre retire 1 retire-rx))
             (loghead 64 (nth 3 txn)))))
  :hints (("Goal"
    :use (s14-intake-writeback-prefix-supplies-the-reached-issue-cursor
          (:instance s14-intake-iterative-idle-state-supplies-the-two-idle-contacts
                     (rootp (s14-iterative-root-site-p pc))
                     (prior (s14-intake-age-two-state entry r0 r1)))
          (:instance s14-intake-twenty-iterative-sites-supply-the-reached-writeback-operand-premise
                     (prior entry) (rx0 r0) (rx1 r1) (rx2 r2))
          (:instance s14-reached-20-iterative-slots-deliver-the-original-transaction-at-age-127
                     (prior (s14-intake-age-two-state entry r0 r1))
                     (issue-rx r2) (locals (s14-entry-locals i j k ell pos))))
    :in-theory (union-theories '(s14-intake-writeback-prior s14-intake-writeback-pre-is-the-actual-low-half-clock
                    s14-selected-entry-decoded-op s14-reached-short-cursor-state-p car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
