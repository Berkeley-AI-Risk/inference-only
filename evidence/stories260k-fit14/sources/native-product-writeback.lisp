(in-package "SV")
(include-book "native-product-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-writeback-bus" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-selected-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-rotary-ready" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-original-selected-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-native-product-window-p (pc age prior rx-bits)
  (if (endp rx-bits) t
    (let ((rx (car rx-bits)))
      (and (s14-native-product-window-p pc (1+ age) (s14-public-native-high prior 1 rx)
                                        (cdr rx-bits))
           (bitp rx)
           (equal (svex-eval (s14-native-product-phase-guard pc age)
                             (s14-public-native-base 1 rx prior)) 1)))))

(local (defthmd s14-product-eval-bitand
  (equal (svex-eval (svex-call 'bitand (list left right)) env)
         (4vec-bitand (svex-eval left env) (svex-eval right env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd s14-product-zero-input-clears-conjunction
  (and (equal (4vec-bitand 0 value) 0) (equal (4vec-bitand value 0) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand)))))

(local (defthmd s14-product-conjunction-with-a-false-test-is-zero
  (implies (and (member-equal test tests) (equal (svex-eval test env) 0))
    (equal (svex-eval (s14-arithmetic-and tests) env) 0))
  :hints (("Goal" :induct (len tests)
    :in-theory (union-theories '((:induction len) member-equal endp s14-arithmetic-and
      s14-product-eval-bitand s14-product-zero-input-clears-conjunction) (theory 'minimal-theory))))))

(local (defthmd s14-product-prior-known-terms-include-the-requested-field
  (implies (member-equal field fields)
    (member-equal (s14-arithmetic-known-word (s14-public-previous-term field))
                  (s14-arithmetic-prior-known-terms fields)))
  :hints (("Goal" :induct (len fields)
    :in-theory (union-theories '((:induction len) member-equal endp acl2::member-of-cons
                                s14-arithmetic-prior-known-terms)
      (theory 'minimal-theory))))))

(local (defthmd s14-product-one-physical-field-required-by-the-guard-is-binary
  (implies (and (member-equal field fields)
                (equal (svex-eval (s14-arithmetic-and
                        (cons phase (s14-arithmetic-prior-known-terms fields))) env) 1))
    (integerp (svex-eval (s14-public-previous-term field) env)))
  :hints (("Goal"
    :use ((:instance s14-product-conjunction-with-a-false-test-is-zero
             (test (s14-arithmetic-known-word (s14-public-previous-term field)))
             (tests (cons phase (s14-arithmetic-prior-known-terms fields))))
          s14-product-prior-known-terms-include-the-requested-field)
    :in-theory (union-theories '(member-equal s14-arithmetic-eval-known-word
        (:e equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-product-conjoin-a-final-known-bit
  (implies (equal (svex-eval bit env) 1)
    (equal (svex-eval (s14-arithmetic-and (append terms (list bit))) env)
           (svex-eval (s14-arithmetic-and terms) env)))
  :hints (("Goal" :induct (len terms)
    :in-theory (union-theories '((:induction len) s14-arithmetic-and binary-append endp
        s14-product-eval-bitand svex-eval-of-quoted car-cons cdr-cons
        (:e svex-kind) (:e svex-quote->val) (:e 4vec-bitand)) (theory 'minimal-theory))))))

(local (defthmd s14-product-selected-operand-guard-tail-is-already-a-list
  (equal (true-list-fix (s14-fast-ready-terms roles)) (s14-fast-ready-terms roles))
  :hints (("Goal" :induct (s14-fast-ready-terms roles)
    :in-theory (enable true-list-fix s14-fast-ready-terms)))))

(local (defthmd s14-product-issue-guard-follows-from-selected-inputs-and-B-fetch-history
  (let ((env (s14-public-native-base 1 issue-rx prior)))
    (implies (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                  (implies (member-equal pc *s14-product-sites-using-retained-b*)
                    (and (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
                         (equal prior (s14-B-history-actual-state (s14-native-cold powerup) reset-rx)))))
      (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)))
  :hints (("Goal" :cases ((member-equal pc *s14-product-sites-using-retained-b*))
    :use (s14-B-cold-and-selected-storage-fetches-establish-the-retained-word
          (:instance s14-product-conjoin-a-final-known-bit
            (terms (cons (s14-arithmetic-live-at pc 2)
                         (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))))
            (bit (s14-arithmetic-known-word (s14-arithmetic-source-word "b")))
            (env (s14-public-native-base 1 issue-rx prior))))
    :in-theory (union-theories '(s14-native-product-phase-guard s14-fast-live-data-guard
      s14-arithmetic-eval-known-word s14-product-selected-operand-guard-tail-is-already-a-list acl2::append-of-nil
      binary-append car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
    :do-not-induct t))))

(defun s14-native-product-issue-payload (prior rx-bits)
  (s14-fast-age-two-payload (s14-public-native-base 1 (car rx-bits) prior)))

(defun s14-native-product-old-dsp-word (trained fields prior)
  (s14-dsp-dout trained (s14-scratch-base-register-word (car fields) prior)
                        (s14-scratch-base-register-word (cadr fields) prior)))

(defun s14-native-product-dsp-pair (fields prior)
  (list (s14-scratch-base-register-word (car fields) prior)
        (s14-scratch-base-register-word (cadr fields) prior)))

(defund s14-native-product-issued-view (pc prior)
  (let ((trainedp (eq (s14-routed-product-kind pc) :weight)))
    (list (s14-scratch-base-register-word *s14-native-product-accumulator* prior)
          (if trainedp '(0 0) (s14-native-product-dsp-pair *s14-native-product-lower-inputs* prior))
          (if trainedp '(0 0) (s14-native-product-dsp-pair *s14-native-product-upper-inputs* prior))
          (if trainedp (s14-native-product-dsp-pair *s14-native-product-trained-inputs* prior) '(0 0)))))

(local (defthmd s14-native-product-site-selects-its-original-kind
  (implies (member-equal pc *s14-native-product-clock-sites*)
    (and (natp pc) (< pc 104) (s14-routed-product-kind pc)
         (equal (s14-scratch-output-operation pc) :product)))
  :hints (("Goal" :in-theory (e/d (s14-scratch-output-operation s14-routed-product-kind)
                              (nth)) :do-not-induct t))))

(local (defthmd s14-product-pairlis-lists-all-five-clock-ages
  (implies (member-equal age '(2 3 4 5 6))
    (member-equal (cons pc age) (pairlis$ (repeat 5 pc) '(2 3 4 5 6))))
  :hints (("Goal" :expand ((repeat 5 pc) (repeat 4 pc) (repeat 3 pc)
                           (repeat 2 pc) (repeat 1 pc) (repeat 0 pc))
    :in-theory (enable pairlis$ member-equal)))))

(local (defthmd s14-product-clock-pair-approved-by-coverage
  (implies (and (member-equal pc pcs) (member-equal age '(2 3 4 5 6)))
    (member-equal (cons pc age) (s14-native-product-clock-pairs pcs)))
  :hints (("Goal" :induct (len pcs)
    :in-theory (enable s14-native-product-clock-pairs s14-product-pairlis-lists-all-five-clock-ages)))))

(local (defthmd s14-product-limit-uses-its-declared-width
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width term) env)
           (4vec-concat width (svex-eval term env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval
                                     svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-product-eval-physical-limit
  (implies (and (natp width) (integerp (svex-eval term env)))
    (equal (svex-eval (s14-public-limit-term width term) env)
           (loghead width (svex-eval term env))))
  :hints (("Goal" :in-theory (e/d (s14-product-limit-uses-its-declared-width
                       4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                       bitops::logapp-of-j-0) (loghead svex-eval s14-public-limit-term))))))

(local (defthmd s14-product-eval-delayed-word
  (implies (and (natp (caddr field))
                (not (equal (svar-fix (s14-public-register-key (cadr field))) "service_rst_n"))
                (not (equal (svar-fix (s14-public-register-key (cadr field))) "uart_rx_d"))
                (not (svex-env-boundp (s14-public-register-key (cadr field))
                                      (cadddr (s14-machine-tables)))))
    (equal (svex-eval (s14-public-previous-term field) (s14-public-native-base 1 rx prior))
           (s14-scratch-base-register-word field prior)))
  :hints (("Goal" :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field (rst 1)))
    :in-theory (union-theories '(s14-scratch-base-register-word) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-native-product-dsp-output-term-denotes-the-vendor-expression
  (implies (member-equal fields (list *s14-native-product-lower-inputs*
                   *s14-native-product-upper-inputs* *s14-native-product-trained-inputs*))
    (equal (svex-eval (s14-native-product-dsp-output trained fields) (s14-public-native-base 1 rx prior))
           (s14-native-product-old-dsp-word trained fields prior)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-native-product-dsp-output s14-native-product-old-dsp-word
        s14-dsp-dout s14-product-eval-delayed-word svex-rewrite-top-correct
        svex-eval-of-svex-subst svex-alist-eval pairlis$ member-equal acons
        (:e svar-p) (:e svar-fix) (:e s14-public-register-key) (:e s14-machine-tables)
        (:e svex-env-boundp) (:e natp) (:e equal) (:e endp) (:e consp)
        (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-product-issue-has-all-eleven-routed-groups
  (implies (member-equal pc *s14-native-product-clock-sites*)
    (equal (len (nth pc *s14-fast-native-all-rows*)) 11))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e nth) (:e len) (:e equal))
                        (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-product-routed-group-is-the-genuine-issued-pin
  (implies (and (member-equal pc *s14-native-product-clock-sites*) (natp group) (< group 11))
    (equal (svex-eval (s14-fitted-selected-source-expression pc group) env)
           (nth group (s14-genuine-multiply-issue-pins pc (s14-fast-age-two-payload env)))))
  :hints (("Goal" :use (s14-product-issue-has-all-eleven-routed-groups
                       s14-fitted-source-expressions-evaluate-the-routed-data)
    :in-theory (union-theories '(s14-genuine-multiply-issue-pins) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-product-capture-words-have-their-numeric-types
  (let* ((kind (s14-routed-product-kind pc)) (raw (s14-genuine-multiply-issue-pins pc payload)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (unsigned-byte-p acl2::*s14-fast-payload-width* payload))
      (and (implies (not (eq kind :mul)) (equal (loghead 64 (nth 1 raw)) (nth 1 raw)))
           (if (eq kind :weight) (and (integerp (nth 7 raw)) (integerp (nth 8 raw)))
             (and (integerp (nth 3 raw)) (integerp (nth 4 raw))
                  (integerp (nth 5 raw)) (integerp (nth 6 raw)))))))
  :hints (("Goal" :cases ((eq (s14-routed-product-kind pc) :weight) (eq (s14-routed-product-kind pc) :mul))
    :use (s14-native-product-site-selects-its-original-kind
          s14-literal-multiply-issue-pins-agree-with-the-physical-source-words)
    :in-theory (union-theories '(s14-multiply-inputs-agree (:type-prescription acl2::loghead-type)
        (:e equal) bitops::loghead-of-loghead-2) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-native-product-issue-captures-the-routed-seed-and-signed-lanes
  (let* ((env (s14-public-native-base 1 rx prior))
         (raw (s14-genuine-multiply-issue-pins pc (s14-fast-age-two-payload env)))
         (kind (s14-routed-product-kind pc))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp rx)
                  (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1))
      (equal (s14-native-product-issued-view pc next)
             (s14-issued-product-registers-spec kind raw nil))))
  :hints
  (("Goal" :cases ((eq (s14-routed-product-kind pc) :weight) (eq (s14-routed-product-kind pc) :mul))
    :use (s14-native-product-site-selects-its-original-kind
          (:instance s14-product-capture-words-have-their-numeric-types
                     (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))
          (:instance s14-fast-age-two-payload-has-the-declared-width (env (s14-public-native-base 1 rx prior)))
          (:instance s14-product-clock-pair-approved-by-coverage (age 2) (pcs *s14-native-product-clock-sites*))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 2) (field *s14-native-product-accumulator*))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 2) (field (car (s14-native-product-dsp-inputs (s14-routed-product-kind pc)))))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 2) (field (cadr (s14-native-product-dsp-inputs (s14-routed-product-kind pc)))))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 2) (field (caddr (s14-native-product-dsp-inputs (s14-routed-product-kind pc)))))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 2) (field (cadddr (s14-native-product-dsp-inputs (s14-routed-product-kind pc))))))
    :in-theory (union-theories '(s14-native-product-issued-view s14-native-product-dsp-pair
                     s14-issued-product-registers-spec
                     s14-native-product-phase-terms s14-native-product-issue-dsp-terms
                     s14-native-product-dsp-inputs s14-product-routed-group-is-the-genuine-issued-pin
                     s14-product-eval-physical-limit s14-scratch-base-register-word
                     assoc-equal acons bitp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
                     (:e binary-append) (:e binary-+) (:e natp) (:e <) (:e eq) (:e equal)
                     (:e endp) (:e consp) (:e car) (:e cdr) (:e nth) (:e loghead)
                     (:e member-equal) car-cons cdr-cons)
                   (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd s14-product-evaluate-operator-calls
  (and (equal (svex-eval (svex-call '+ (list x y)) env)
              (4vec-plus (svex-eval x env) (svex-eval y env)))
       (equal (svex-eval (svex-call 'b- (list x y)) env)
              (4vec-minus (svex-eval x env) (svex-eval y env)))
       (equal (svex-eval (svex-call 'signx (list x y)) env)
              (4vec-sign-ext (svex-eval x env) (svex-eval y env)))
       (equal (svex-eval (svex-call 'concat (list 26 0 x)) env)
              (4vec-concat 26 0 (svex-eval x env))))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply)
      (4vec-plus 4vec-minus 4vec-sign-ext 4vec-concat))))))

(local (defthmd s14-product-four-valued-operators-on-binary-words
  (and (implies (and (posp width) (integerp x))
         (equal (4vec-sign-ext width x) (logext width x)))
       (implies (and (natp width) (integerp x))
         (and (equal (4vec-concat width 0 x) (ash x width))
              (equal (4vec-concat width x 0) (loghead width x))))
       (implies (and (integerp x) (integerp y))
         (and (equal (4vec-plus x y) (+ x y))
              (equal (4vec-minus x y) (- x y)))))
  :hints (("Goal" :in-theory (e/d (4vec-sign-ext 4vec-plus 4vec-minus 4vec-concat
      2vec-p 2vec->val 4vec 4vec-p 4vec->upper 4vec->lower
      bitops::logapp-of-i-0 bitops::logapp-of-j-0) (logext ash loghead))))))

(local (defthmd s14-product-registered-DSP-word-has-its-vendor-width
  (implies (and (booleanp trained)
                (integerp (s14-scratch-base-register-word (car fields) prior))
                (integerp (s14-scratch-base-register-word (cadr fields) prior)))
    (let* ((width (if trained 48 63)) (word (s14-native-product-old-dsp-word trained fields prior)))
      (and (integerp word) (equal (loghead width word) word))))
  :hints (("Goal" :cases ((equal trained t))
    :use ((:instance s14-literal-general-dsp-produces-the-signed27-by-signed36-product
             (a (s14-scratch-base-register-word (car fields) prior))
             (b (s14-scratch-base-register-word (cadr fields) prior)))
          (:instance s14-literal-w10-dsp-produces-the-signed27-by-signed18-product
             (a (s14-scratch-base-register-word (car fields) prior))
             (b (s14-scratch-base-register-word (cadr fields) prior))))
    :in-theory (union-theories '(s14-native-product-old-dsp-word booleanp
        bitops::loghead-of-loghead-2 (:type-prescription acl2::loghead-type)) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-product-age-three-guard-makes-the-previous-field-binary
  (let ((fields (cons *s14-native-product-accumulator*
                      (s14-native-product-dsp-inputs (s14-routed-product-kind pc)))))
    (implies (and (member-equal field fields)
                  (equal (svex-eval (s14-native-product-phase-guard pc 3)
                                    (s14-public-native-base 1 rx prior)) 1))
      (integerp (svex-eval (s14-public-previous-term field) (s14-public-native-base 1 rx prior)))))
  :hints (("Goal" :use ((:instance s14-product-one-physical-field-required-by-the-guard-is-binary
       (fields (cons *s14-native-product-accumulator*
                     (s14-native-product-dsp-inputs (s14-routed-product-kind pc))))
       (phase (s14-arithmetic-live-at pc 3)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-native-product-phase-guard (:e equal)) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-product-binary-register-projection-already-fits
  (implies (and (natp width) (integerp (4vec-concat width word 0)))
    (equal (loghead width (4vec-concat width word 0)) (4vec-concat width word 0)))
  :hints (("Goal" :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower
      2vec-p 2vec->val bitops::logapp-of-j-0 bitops::loghead-of-loghead-2) (loghead))))))

(local (defthmd s14-product-signed-extended-and-shifted-values-are-binary
  (and (integerp (logext width x)) (integerp (ash x width))
       (implies (and (integerp x) (integerp y))
         (and (integerp (+ x y)) (integerp (- x y)))))))

(defthmd s14-native-product-at-age-three-is-the-routed-dsp-product
  (let* ((env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx))
         (issued (s14-native-product-issued-view pc prior)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp rx)
                  (equal (svex-eval (s14-native-product-phase-guard pc 3) env) 1))
      (equal (list (s14-scratch-base-register-word *s14-native-product-accumulator* next)
                   (s14-scratch-base-register-word *s14-native-product-registered* next))
             (s14-routed-product-stage pc issued 0 nil))))
  :hints
  (("Goal" :cases ((eq (s14-routed-product-kind pc) :weight))
    :use (s14-native-product-site-selects-its-original-kind
          (:instance s14-product-clock-pair-approved-by-coverage (age 3) (pcs *s14-native-product-clock-sites*))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 3) (field *s14-native-product-accumulator*))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (age 3) (field *s14-native-product-registered*))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field *s14-native-product-accumulator*))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field (car *s14-native-product-lower-inputs*)))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field (cadr *s14-native-product-lower-inputs*)))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field (car *s14-native-product-upper-inputs*)))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field (cadr *s14-native-product-upper-inputs*)))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field (car *s14-native-product-trained-inputs*)))
          (:instance s14-product-age-three-guard-makes-the-previous-field-binary
                     (field (cadr *s14-native-product-trained-inputs*)))
          (:instance s14-product-registered-DSP-word-has-its-vendor-width
                     (trained nil) (fields *s14-native-product-lower-inputs*))
          (:instance s14-product-registered-DSP-word-has-its-vendor-width
                     (trained nil) (fields *s14-native-product-upper-inputs*))
          (:instance s14-product-registered-DSP-word-has-its-vendor-width
                     (trained t) (fields *s14-native-product-trained-inputs*))
          (:instance s14-native-product-dsp-output-term-denotes-the-vendor-expression
                     (trained nil) (fields *s14-native-product-lower-inputs*))
          (:instance s14-native-product-dsp-output-term-denotes-the-vendor-expression
                     (trained nil) (fields *s14-native-product-upper-inputs*))
          (:instance s14-native-product-dsp-output-term-denotes-the-vendor-expression
                     (trained t) (fields *s14-native-product-trained-inputs*))
          (:instance s14-aged-three-native-product-register-takes-the-literal-dsp-outputs
                     (issued (s14-native-product-issued-view pc prior))
                     (previous-product 0) (other-issue-data nil)))
    :in-theory (union-theories '(s14-native-product-phase-terms s14-native-product-result-term
                     s14-native-product-old-dsp-word s14-native-product-issued-view
                     s14-native-product-dsp-pair s14-routed-vendor-output s14-mapped-product-word
                     s14-native-product-dsp-inputs s14-product-eval-delayed-word
                     s14-product-limit-uses-its-declared-width s14-product-evaluate-operator-calls
                     s14-product-four-valued-operators-on-binary-words
                     s14-product-binary-register-projection-already-fits
                     s14-product-signed-extended-and-shifted-values-are-binary
                     s14-scratch-base-register-word assoc-equal acons nth posp bitp
                     svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
                     (:e member-equal) (:e svar-fix) (:e s14-public-register-key) (:e s14-machine-tables)
                     (:e svex-env-boundp) (:e natp) (:e equal) (:e binary-append) (:e zp) (:e binary-+)
                     (:e loghead) (:e car) (:e cdr) (:e consp) (:e cons) (:e booleanp)
                     car-cons cdr-cons)
                   (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd s14-product-mac-guard-makes-the-previous-field-binary
  (let ((fields (if (equal age 4) (list *s14-native-product-accumulator* *s14-native-product-registered*)
                  (list *s14-native-product-mac*))))
    (implies (and (member-equal age '(4 5 6)) (member-equal field fields)
                  (equal (svex-eval (s14-native-product-phase-guard pc age)
                                    (s14-public-native-base 1 rx prior)) 1))
      (integerp (svex-eval (s14-public-previous-term field) (s14-public-native-base 1 rx prior)))))
  :hints (("Goal" :use ((:instance s14-product-one-physical-field-required-by-the-guard-is-binary
       (fields (if (equal age 4) (list *s14-native-product-accumulator* *s14-native-product-registered*)
                 (list *s14-native-product-mac*)))
       (phase (s14-arithmetic-live-at pc age)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-native-product-phase-guard member-equal (:e equal)
        (:e cons) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-product-mac-clock-age-is-a-seven-bit-index
  (implies (member-equal age '(4 5 6)) (unsigned-byte-p 7 age))))

(defthmd s14-native-product-mac-adds-or-subtracts-at-four-and-holds-through-six
  (let* ((env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx))
         (acc (s14-scratch-base-register-word *s14-native-product-accumulator* prior))
         (product (s14-scratch-base-register-word *s14-native-product-registered* prior))
         (mac (s14-scratch-base-register-word *s14-native-product-mac* prior)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp rx)
                  (member-equal age '(4 5 6))
                  (equal (svex-eval (s14-native-product-phase-guard pc age) env) 1))
      (equal (s14-scratch-base-register-word *s14-native-product-mac* next)
             (s14-routed-mac-stage pc age acc product mac 0 0 0))))
  :hints
  (("Goal" :cases ((equal age 4) (equal age 5) (eq (s14-routed-product-kind pc) :msub))
    :use (s14-native-product-site-selects-its-original-kind
          s14-product-mac-clock-age-is-a-seven-bit-index
          (:instance s14-product-clock-pair-approved-by-coverage (pcs *s14-native-product-clock-sites*))
          (:instance s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
                     (field *s14-native-product-mac*))
          (:instance s14-product-mac-guard-makes-the-previous-field-binary
                     (field *s14-native-product-accumulator*))
          (:instance s14-product-mac-guard-makes-the-previous-field-binary
                     (field *s14-native-product-registered*))
          (:instance s14-product-mac-guard-makes-the-previous-field-binary
                     (field *s14-native-product-mac*))
          (:instance s14-aged-four-mac-register-adds-or-subtracts-and-later-clocks-hold
            (previous (s14-scratch-base-register-word *s14-native-product-mac* prior))
            (acc (s14-scratch-base-register-word *s14-native-product-accumulator* prior))
            (product (s14-scratch-base-register-word *s14-native-product-registered* prior))
            (other-low 0) (other-high 0) (other-trained 0)))
    :in-theory (union-theories '(s14-native-product-phase-terms s14-scratch-base-register-word
       s14-product-eval-delayed-word s14-product-limit-uses-its-declared-width
       s14-product-evaluate-operator-calls s14-product-four-valued-operators-on-binary-words
       s14-product-binary-register-projection-already-fits
       s14-product-signed-extended-and-shifted-values-are-binary
       assoc-equal acons bitp member-equal (:e s14-public-register-key) (:e svar-fix)
       (:e s14-machine-tables) (:e svex-env-boundp) (:e natp) (:e equal) (:e cons)
       (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defun s14-mac-writeback-composition-instances ()
  (let* ((s3 '(s14-public-native-high prior 1 r2))
         (s4 `(s14-public-native-high ,s3 1 r3))
         (s5 `(s14-public-native-high ,s4 1 r4))
         (s6 `(s14-public-native-high ,s5 1 r5)))
    `((:instance s14-native-product-issue-captures-the-routed-seed-and-signed-lanes (rx r2))
      (:instance s14-native-product-at-age-three-is-the-routed-dsp-product (prior ,s3) (rx r3))
      (:instance s14-native-product-mac-adds-or-subtracts-at-four-and-holds-through-six (prior ,s4) (rx r4) (age 4))
      (:instance s14-native-product-mac-adds-or-subtracts-at-four-and-holds-through-six (prior ,s5) (rx r5) (age 5))
      (:instance s14-native-product-mac-adds-or-subtracts-at-four-and-holds-through-six (prior ,s6) (rx r6) (age 6))))))

(make-event
 (value
  `(defthmd s14-native-mac-at-age-seven-matches-the-routed-clock-pipeline
     (let* ((rx-bits (list r2 r3 r4 r5 r6))
            (payload (s14-native-product-issue-payload prior rx-bits))
            (raw (s14-genuine-multiply-issue-pins pc payload))
            (retire-prior (s14-native-arithmetic-history prior rx-bits)))
           (implies (and (member-equal pc *s14-native-product-clock-sites*)
                     (s14-native-product-window-p pc 2 prior rx-bits))
         (equal (s14-scratch-base-register-word *s14-native-product-mac* retire-prior)
                (nth 3 (s14-routed-multiply-through-writeback pc raw nil 0 0 0 nil)))))
     :hints
     (("Goal"
       :use (s14-native-product-site-selects-its-original-kind
             (:instance s14-routed-issue-really-captures-the-operand-pins-and-seed
                (raw (s14-genuine-multiply-issue-pins pc
                         (s14-native-product-issue-payload prior (list r2 r3 r4 r5 r6))))
                (old nil) (acc 0))
             ,@(s14-mac-writeback-composition-instances))
       :in-theory (union-theories '(s14-native-arithmetic-history s14-native-product-window-p
                        s14-native-product-issue-payload s14-routed-multiply-through-writeback
                        s14-aged-four-mac-register-adds-or-subtracts-and-later-clocks-hold
                        (:e unsigned-byte-p) (:e equal) (:e natp) (:e binary-+)
                        (:e <) (:e endp) (:e nth) (:e member-equal) (:e zp) nth
                        car-cons cdr-cons) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))))

(defthmd s14-all-34-product-sites-write-the-original-word-on-the-real-age-seven-clock
  (let* ((rx-bits (list r2 r3 r4 r5 r6))
         (payload (s14-native-product-issue-payload prior rx-bits))
         (retire-prior (s14-native-arithmetic-history prior rx-bits))
         (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
         (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (rom (acl2::stories260k-fixed-rom))
         (snapshot (mv-nth 1 (s14-native-half-clock retire-prior 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (acl2::m5d-live-coordinate-p pc 2 i j k ell pos limit)
                  (bitp r2)
                  (equal (svex-eval (s14-fast-live-data-guard pc)
                                    (s14-public-native-base 1 r2 prior)) 1)
                  (implies (member-equal pc *s14-product-sites-using-retained-b*)
                    (and (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
                         (equal prior (s14-B-history-actual-state (s14-native-cold powerup) reset-rx))))
                  (s14-native-product-window-p pc 3 (s14-public-native-high prior 1 r2) (list r3 r4 r5 r6))
                  (equal (s14-genuine-multiply-operands pc payload)
                         (s14-m1-multiply-source-words decoded ram rom tape))
                  (bitp retire-rx)
                  (equal (svex-eval (s14-arithmetic-live-at pc 7)
                                    (s14-public-native-base 1 retire-rx retire-prior)) 1)
                  (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) retire-prior) pc))
      (let ((write-word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-scratch-base-register-word *s14-native-product-mac* retire-prior) write-word)
             (equal (s14-native-store-result-projection 64 snapshot) write-word)))))
  :hints
  (("Goal"
    :use (s14-native-product-site-selects-its-original-kind
          (:instance s14-product-issue-guard-follows-from-selected-inputs-and-B-fetch-history (issue-rx r2))
          s14-native-mac-at-age-seven-matches-the-routed-clock-pipeline
          (:instance s14-fast-age-two-payload-has-the-declared-width
            (env (s14-public-native-base 1 r2 prior)))
          (:instance s14-reached-product-with-matching-selected-issue-words-holds-the-original-transaction-at-writeback
            (age 2) (payload (s14-native-product-issue-payload prior (list r2 r3 r4 r5 r6)))
            (old nil) (acc 0) (previous-product 0) (mac 0) (changing nil))
          (:instance s14-fitted-total-multiply-from-genuine-issue-pins-through-age-seven
            (payload (s14-native-product-issue-payload prior (list r2 r3 r4 r5 r6)))
            (old nil) (acc 0) (previous-product 0) (mac 0) (changing nil))
          (:instance s14-only-the-prior-pc-and-chosen-arithmetic-register-need-known-bits-for-the-actual-result-bus
            (prior (s14-native-arithmetic-history prior (list r2 r3 r4 r5 r6))) (rx retire-rx)))
    :in-theory (union-theories '(s14-scratch-stored-field-knownp s14-scratch-base-register-word
        s14-native-product-issue-payload
        s14-native-product-window-p
        s14-native-mac-word bitops::loghead-of-loghead-2
        s14-product-binary-register-projection-already-fits
        s14-fitted-masked-word-is-binary-iff-the-low-width-is-binary
        (:e s14-scratch-selected-pc-field) (:e s14-scratch-selected-register-field)
        natp nth (:e nth) car-cons cdr-cons (:e zp) (:e binary-+)
        (:type-prescription acl2::loghead-type) (:e equal))
        (theory 'minimal-theory))
    :do-not-induct t)))
