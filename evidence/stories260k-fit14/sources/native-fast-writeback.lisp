(in-package "SV")
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-rotary-ready" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-enable" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-selected-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-writeback-bus" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s14-native-fast-Q (prior)
  (s14-scratch-base-register-word *s14-fast-q-field* prior))

(local (defthmd s14-fast-prior-capture-source-reads-the-register
  (equal (svex-eval (s14-fast-clock-source nil) (s14-public-native-base 1 rx prior))
         (s14-native-fast-Q prior))
  :hints (("Goal"
    :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field
            (field *s14-fast-q-field*) (rst 1)))
    :in-theory (union-theories '(s14-fast-clock-source s14-native-fast-Q s14-scratch-base-register-word
        (:e s14-public-register-key) (:e svar-fix) (:e svex-env-boundp) (:e s14-machine-tables)
        (:e natp) (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-fast-evaluate-conjunction-of-bits
  (implies (and (bitp (svex-eval left env)) (bitp (svex-eval right env)))
    (equal (svex-eval (svex-call 'bitand (list left right)) env)
           (if (and (equal (svex-eval left env) 1) (equal (svex-eval right env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply 4vec-bitand)))))

(local (defthmd s14-fast-guard-uses-knownness-of-the-selected-register-input
  (implies (and (booleanp capturep)
                (equal (svex-eval (s14-fast-formal-word "formal/simple-issue-enable") env)
                       (if capturep (logmask 64) 0))
                (integerp (svex-eval (s14-fast-clock-source capturep) env)))
    (equal (svex-eval (s14-fast-clock-guard capturep) env) 1))
  :hints (("Goal" :cases ((equal capturep t))
    :in-theory (union-theories '(s14-fast-clock-guard s14-arithmetic-and
      s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word
      s14-fast-evaluate-conjunction-of-bits booleanp bitp svex-eval-of-quoted
      (:e svex-kind) (:e svex-quote->val) (:e equal) (:e logmask)
      (:e endp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-fast-Q-holds-on-each-live-interior-clock
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (member-equal pc *s14-fast-certified-sites*) (member-equal age '(3 4 5 6))
                  (bitp rx) (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1)
                  (integerp (s14-native-fast-Q prior)))
      (equal (s14-native-fast-Q (s14-public-native-high prior 1 rx))
             (s14-native-fast-Q prior))))
  :hints (("Goal" :use ((:instance s14-fast-capture-only-at-age-two-otherwise-hold-before-writeback
                       (env (s14-public-native-base 1 rx prior)))
           (:instance s14-fast-prior-capture-source-reads-the-register)
           (:instance s14-real-fast-register-captures-or-holds-on-the-fitted-rising-edge (capturep nil))
           (:instance s14-fast-guard-uses-knownness-of-the-selected-register-input
                       (capturep nil) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-native-fast-Q s14-scratch-base-register-word
                    member-equal car-cons cdr-cons (:e booleanp) (:e equal))
                 (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-fast-evaluate-bitand-with-a-false-left
  (implies (equal (svex-eval left env) 0)
    (equal (svex-eval (svex-call 'bitand (list left right)) env) 0))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand 3vec-bitand)))))

(local (defthmd s14-fast-false-head-makes-conjunction-false
  (implies (and (consp tests) (equal (svex-eval (car tests) env) 0))
    (equal (svex-eval (s14-arithmetic-and tests) env) 0))
  :hints (("Goal" :expand ((s14-arithmetic-and tests))
    :in-theory (union-theories '(endp s14-fast-evaluate-bitand-with-a-false-left) (theory 'minimal-theory))))))

(local (defthmd s14-fast-live-data-implies-the-age-two-control
  (implies (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1)
    (equal (svex-eval (s14-arithmetic-live-at pc 2) env) 1))
  :hints (("Goal" :cases ((equal (svex-eval (s14-arithmetic-live-at pc 2) env) 0))
    :in-theory (union-theories '(s14-fast-writeback-data-guard s14-fast-live-data-guard
      s14-fast-false-head-makes-conjunction-false s14-arithmetic-live-uses-the-fitted-phase-contacts
      svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-fast-age-two-captures-the-routed-operand-result
  (let* ((env (s14-public-native-base 1 rx prior)) (payload (s14-fast-age-two-payload env)))
    (implies (and (natp pc) (< pc 104) (member-equal pc *s14-fast-certified-sites*)
                  (bitp rx) (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1)
                  (integerp (s14-traced-simple-d pc payload)))
      (equal (s14-native-fast-Q (s14-public-native-high prior 1 rx))
             (s14-traced-simple-d pc payload))))
  :hints (("Goal"
    :use ((:instance s14-fitted-fast-D-receives-the-selected-add-sub-and-lookup-expressions (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fitted-fast-source-expressions-evaluate-the-routed-data (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fast-live-data-implies-the-age-two-control (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fast-capture-only-at-age-two-otherwise-hold-before-writeback (age 2) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fast-guard-uses-knownness-of-the-selected-register-input (capturep t) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-real-fast-register-captures-or-holds-on-the-fitted-rising-edge (capturep t)))
    :in-theory (union-theories '(s14-native-fast-Q s14-scratch-base-register-word
                    s14-fast-selected-D-expression s14-fast-clock-source
                    (:e member-equal) (:e booleanp)
                    (:e equal) (:e logmask)) (theory 'minimal-theory))
    :do-not-induct t)))

(local (defthmd s14-fast-nonempty-window-uses-a-hold-age
  (implies (and (consp rx-bits) (natp age) (<= 3 age) (<= (+ age (len rx-bits)) 7))
    (member-equal age '(3 4 5 6)))
  :hints (("Goal" :cases ((equal age 3) (equal age 4) (equal age 5) (equal age 6))
    :in-theory (enable len member-equal)))))

(defthmd s14-native-fast-history-keeps-the-real-Q-until-age-seven
  (implies (and (member-equal pc *s14-fast-certified-sites*)
                (natp age) (<= 3 age) (<= (+ age (len rx-bits)) 7)
                (s14-native-arithmetic-window-p pc age prior rx-bits)
                (integerp (s14-native-fast-Q prior)))
    (equal (s14-native-fast-Q (s14-native-arithmetic-history prior rx-bits))
           (s14-native-fast-Q prior)))
  :hints (("Goal" :induct (s14-native-arithmetic-window-p pc age prior rx-bits)
    :in-theory (e/d (s14-native-arithmetic-history s14-native-arithmetic-window-p)
                    (s14-native-fast-Q s14-public-native-high s14-public-native-base
                     s14-arithmetic-live-at svex-eval member-equal acl2::member-of-cons)))
   ("Subgoal *1/2" :use (s14-fast-nonempty-window-uses-a-hold-age
       (:instance s14-fast-Q-holds-on-each-live-interior-clock (rx (car rx-bits)))))))

(local (defthmd s14-fast-site-classification-is-consistent
  (implies (member-equal pc *s14-fast-certified-sites*)
    (and (natp pc) (< pc 104) (s14-simple-pc-p pc)
         (equal (s14-scratch-output-operation pc) :fast)))
  :hints (("Goal" :in-theory (e/d (s14-simple-pc-p s14-result-field
                                  s14-scratch-output-operation)
                              (s14-routed-product-kind nth))
           :do-not-induct t))))

(local (defthmd s14-fast-transaction-value-from-the-existing-routed-arithmetic-proof
  (implies (and (member-equal pc *s14-fast-certified-sites*)
                (unsigned-byte-p acl2::*s14-fast-payload-width* payload)
                (s14-physical-issue-source-domain pc payload)
                (equal (car (nth pc *s14-pc-insns*)) (caar decoded))
                (equal (s14-simple-physical-words pc payload)
                       (s14-simple-m1-transaction-reads decoded ram rom tape)))
    (equal (s14-traced-simple-d pc payload)
           (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
  :hints (("Goal"
    :use (s14-fast-site-classification-is-consistent
          s14-physical-fast-d-is-the-program-operand-result
          (:instance s14-real-m1-fast-transaction-value-on-the-fitted-destination-data-bus
                     (initial 0) (unrelated nil) (other-mac 0) (other-quotient 0) (other-root 0))
          (:instance s14-all-50-native-fast-embed-and-lut-sites-drive-the-exact-destination-data-bus
                     (initial 0) (unrelated nil) (other-mac 0) (other-quotient 0) (other-root 0)))
    :in-theory (union-theories '((:e integerp)) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-writeback-fast-register-is-the-prior-selected-result-bus
  (implies (and (member-equal pc *s14-fast-certified-sites*)
                (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior) pc)
                (integerp (s14-native-fast-Q prior)))
    (equal (s14-native-store-result-projection 64 (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
           (s14-native-fast-Q prior)))
  :hints (("Goal" :use (s14-fast-site-classification-is-consistent
        s14-only-the-prior-pc-and-chosen-arithmetic-register-need-known-bits-for-the-actual-result-bus)
    :in-theory (union-theories '(s14-scratch-stored-field-knownp s14-scratch-base-register-word s14-native-fast-Q
        (:e s14-scratch-selected-pc-field) (:e s14-scratch-selected-register-field) natp
        s14-fitted-masked-word-is-binary-iff-the-low-width-is-binary car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-fast-data-readiness-from-selected-current-and-previous-rotary-words
  (let ((env (s14-public-native-base 1 issue-rx issue-prior)))
    (implies (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                  (implies (member-equal pc '(29 37 38 39))
                    (s14-rotary-even-issue-supplies-retained-b-p pc even-prior even-edges even-rx issue-prior)))
      (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1)))
  :hints (("Goal" :cases ((member-equal pc '(29 37 38 39)))
    :use ((:instance s14-rotary-even-saturation-history-establishes-retained-B
                     (prior even-prior) (edges even-edges)))
    :in-theory (union-theories '(s14-fast-writeback-data-guard s14-arithmetic-and
       s14-arithmetic-eval-known-word s14-fast-evaluate-conjunction-of-bits bitp
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e endp) (:e equal)
       car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-all-50-fast-sites-write-the-original-word-on-the-real-age-seven-clock
  (let* ((env (s14-public-native-base 1 issue-rx issue-prior))
         (payload (s14-fast-age-two-payload env))
         (decoded (list (nth pc *s14-pc-insns*) locals))
         (after-issue (s14-public-native-high issue-prior 1 issue-rx))
         (retire-prior (s14-native-arithmetic-history after-issue hold-rx))
         (snapshot (mv-nth 1 (s14-native-half-clock retire-prior 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-fast-certified-sites*)
                  (bitp issue-rx) (bitp retire-rx)
                  (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                  (implies (member-equal pc '(29 37 38 39))
                    (s14-rotary-even-issue-supplies-retained-b-p pc even-prior even-edges even-rx issue-prior))
                  (s14-physical-issue-source-domain pc payload)
                  (equal (s14-simple-physical-words pc payload)
                         (s14-simple-m1-transaction-reads decoded ram rom tape))
                  (equal (len hold-rx) 4)
                  (s14-native-arithmetic-window-p pc 3 after-issue hold-rx)
                  (equal (svex-eval (s14-arithmetic-live-at pc 7)
                                    (s14-public-native-base 1 retire-rx retire-prior)) 1)
                  (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) retire-prior) pc))
      (let ((write-word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-native-fast-Q retire-prior) write-word)
             (equal (s14-native-store-result-projection 64 snapshot) write-word)))))
  :hints (("Goal"
    :use (s14-fast-site-classification-is-consistent
          s14-fast-data-readiness-from-selected-current-and-previous-rotary-words
          (:instance s14-fast-age-two-payload-has-the-declared-width
            (env (s14-public-native-base 1 issue-rx issue-prior)))
          (:instance s14-fast-transaction-value-from-the-existing-routed-arithmetic-proof
            (decoded (list (nth pc *s14-pc-insns*) locals))
            (payload (s14-fast-age-two-payload (s14-public-native-base 1 issue-rx issue-prior))))
          (:instance s14-fast-age-two-captures-the-routed-operand-result (prior issue-prior) (rx issue-rx))
          (:instance s14-native-fast-history-keeps-the-real-Q-until-age-seven
            (age 3) (prior (s14-public-native-high issue-prior 1 issue-rx)) (rx-bits hold-rx))
          (:instance s14-writeback-fast-register-is-the-prior-selected-result-bus
            (prior (s14-native-arithmetic-history (s14-public-native-high issue-prior 1 issue-rx) hold-rx))
            (rx retire-rx)))
    :in-theory (union-theories '(car-cons cdr-cons (:e binary-+)
                                 (:e <) (:e natp) (:type-prescription acl2::loghead-type))
                               (theory 'minimal-theory))
    :do-not-induct t)))

; A reached ISSUE can supply the same fitted guard directly.
(defthmd s14-fast-sites-retire-the-original-word-from-the-sampled-writeback-guard
  (let* ((env (s14-public-native-base 1 issue-rx issue-prior))
         (payload (s14-fast-age-two-payload env))
         (decoded (list (nth pc *s14-pc-insns*) locals))
         (after-issue (s14-public-native-high issue-prior 1 issue-rx))
         (retire-prior (s14-native-arithmetic-history after-issue hold-rx))
         (snapshot (mv-nth 1 (s14-native-half-clock retire-prior 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-fast-certified-sites*)
                  (bitp issue-rx) (bitp retire-rx)
                  (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1)
                  (s14-physical-issue-source-domain pc payload)
                  (equal (s14-simple-physical-words pc payload)
                         (s14-simple-m1-transaction-reads decoded ram rom tape))
                  (equal (len hold-rx) 4)
                  (s14-native-arithmetic-window-p pc 3 after-issue hold-rx)
                  (equal (svex-eval (s14-arithmetic-live-at pc 7)
                                    (s14-public-native-base 1 retire-rx retire-prior)) 1)
                  (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) retire-prior) pc))
      (let ((write-word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-native-fast-Q retire-prior) write-word)
             (equal (s14-native-store-result-projection 64 snapshot) write-word)))))
  :hints (("Goal"
    :use (s14-fast-site-classification-is-consistent
          (:instance s14-fast-age-two-payload-has-the-declared-width
            (env (s14-public-native-base 1 issue-rx issue-prior)))
          (:instance s14-fast-transaction-value-from-the-existing-routed-arithmetic-proof
            (decoded (list (nth pc *s14-pc-insns*) locals))
            (payload (s14-fast-age-two-payload (s14-public-native-base 1 issue-rx issue-prior))))
          (:instance s14-fast-age-two-captures-the-routed-operand-result (prior issue-prior) (rx issue-rx))
          (:instance s14-native-fast-history-keeps-the-real-Q-until-age-seven
            (age 3) (prior (s14-public-native-high issue-prior 1 issue-rx)) (rx-bits hold-rx))
          (:instance s14-writeback-fast-register-is-the-prior-selected-result-bus
            (prior (s14-native-arithmetic-history (s14-public-native-high issue-prior 1 issue-rx) hold-rx))
            (rx retire-rx)))
    :in-theory (union-theories '(car-cons cdr-cons (:e binary-+)
                                 (:e <) (:e natp) (:type-prescription acl2::loghead-type))
                               (theory 'minimal-theory))
    :do-not-induct t)))
