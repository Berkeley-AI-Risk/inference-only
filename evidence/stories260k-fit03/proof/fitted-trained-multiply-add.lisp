; All eight weighted multiply-add instructions in the sampled fit03 consume
; the W10 coefficient, the selected A16 input and the row's 40-bit sum.
(in-package "SV")
(include-book "fitted-trained-projection-scaling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; PC order is Q, K, V, attention output, gate, up, feed-forward output, vocabulary.
(defconst *ts-mw-sites* '(11 15 19 54 68 72 85 99))
(defun ts-mw-bank (pc)
 (case pc (11 "q") (15 "k") (19 "v") (68 "gate") (72 "up") (99 "logit") (otherwise "out")))
(defun ts-mw-path (bank high reg)
 (list* "core" (concatenate 'string bank "_mem_" bank "_mem_0_" (if high "1_s" "0_s")) reg))
(defun ts-mw-accumulator-input (pc)
 (let ((bank (ts-mw-bank pc)))
  (svex-call 'concat (list 32 (ts-launch-word 32 (ts-mw-path bank nil "bp_reg_sync") nil)
     (ts-launch-word 8 (ts-mw-path bank t "bp_reg_sync") nil)))))
(defun ts-mw-activation (pc)
 (case pc (54 (ts-launch-word 16 (ts-mw-path "att" nil "bp_reg_sync") nil))
          (85 (ts-launch-word 16 (ts-mw-path "gate" nil "bp_reg_sync") nil))
          (otherwise (ts-head-arithmetic-field :norm))))
(defun ts-mw-issue-site-p (site) (member-equal site '(:issue-acc :issue-a :issue-b)))
(defun ts-mw-age (site) (if (eq site :issue-acc) 2 (ts-head-arithmetic-site-age site)))
(defun ts-mw-actual (site)
 (case site (:issue-acc (ts-head-arithmetic-next :acc)) (:store (ts-head-score-word-form "head_score" 40))
       (otherwise (ts-head-arithmetic-hardware site))))
(defun ts-mw-expected (pc site)
 (case site (:issue-acc (ts-mw-accumulator-input pc)) (:issue-b (s14-public-limit-term 18 (svex-call 'signx (list 16 (ts-mw-activation pc)))))
      (:store (ts-head-arithmetic-field :mac)) (otherwise (ts-head-arithmetic-reference site))))
(defun ts-mw-typed (pc site)
 (case site (:issue-acc (ts-head-clock-sized 40 (ts-mw-accumulator-input pc))) (:issue-b (ts-head-clock-sized 16 (ts-mw-activation pc)))
   (:store (ts-head-clock-sized 40 (ts-head-arithmetic-field :mac)))
   (otherwise (ts-head-arithmetic-width-tests (ts-head-arithmetic-data-used site)))))
(defun ts-mw-guard (pc site)
 (m5d-vg-all (list (if (ts-mw-issue-site-p site) (ts-factor-cursor pc 2) (ts-gm-clock *ts-mw-sites* (ts-mw-age site)))
        (if (and (eq site :issue-acc) (equal pc 54)) (ts-head-clock-sized 48 (ts-rms-ss t nil)) 1)
        (ts-mw-typed pc site))))
(defun ts-mw-pair (pc site actual) (ts-qd-selected (ts-mw-guard pc site) (if actual (ts-mw-actual site) (ts-mw-expected pc site))))

; Check instruction-specific operand selection and the shared DSP pipeline.
(ts-factor-compare (ts-mw-pair 0 :dsp t) (ts-mw-pair 0 :dsp nil) ts-mw-0-dsp)
(ts-factor-compare (ts-mw-pair 0 :product t) (ts-mw-pair 0 :product nil) ts-mw-0-product)
(ts-factor-compare (ts-mw-pair 0 :hold-acc t) (ts-mw-pair 0 :hold-acc nil) ts-mw-0-hold-acc)
(ts-factor-compare (ts-mw-pair 0 :add t) (ts-mw-pair 0 :add nil) ts-mw-0-add)
(ts-factor-compare (ts-mw-pair 0 :mac-hold-5 t) (ts-mw-pair 0 :mac-hold-5 nil) ts-mw-0-mac-hold-5)
(ts-factor-compare (ts-mw-pair 0 :mac-hold-6 t) (ts-mw-pair 0 :mac-hold-6 nil) ts-mw-0-mac-hold-6)
(ts-factor-compare (ts-mw-pair 0 :store t) (ts-mw-pair 0 :store nil) ts-mw-0-store)
(ts-factor-compare (ts-mw-pair 11 :issue-acc t) (ts-mw-pair 11 :issue-acc nil) ts-mw-11-issue-acc)
(ts-factor-compare (ts-mw-pair 11 :issue-a t) (ts-mw-pair 11 :issue-a nil) ts-mw-11-issue-a)
(ts-factor-compare (ts-mw-pair 11 :issue-b t) (ts-mw-pair 11 :issue-b nil) ts-mw-11-issue-b)
(ts-factor-compare (ts-mw-pair 15 :issue-acc t) (ts-mw-pair 15 :issue-acc nil) ts-mw-15-issue-acc)
(ts-factor-compare (ts-mw-pair 15 :issue-a t) (ts-mw-pair 15 :issue-a nil) ts-mw-15-issue-a)
(ts-factor-compare (ts-mw-pair 15 :issue-b t) (ts-mw-pair 15 :issue-b nil) ts-mw-15-issue-b)
(ts-factor-compare (ts-mw-pair 19 :issue-acc t) (ts-mw-pair 19 :issue-acc nil) ts-mw-19-issue-acc)
(ts-factor-compare (ts-mw-pair 19 :issue-a t) (ts-mw-pair 19 :issue-a nil) ts-mw-19-issue-a)
(ts-factor-compare (ts-mw-pair 19 :issue-b t) (ts-mw-pair 19 :issue-b nil) ts-mw-19-issue-b)
(ts-factor-compare (ts-mw-pair 54 :issue-acc t) (ts-mw-pair 54 :issue-acc nil) ts-mw-54-issue-acc)
(ts-factor-compare (ts-mw-pair 54 :issue-a t) (ts-mw-pair 54 :issue-a nil) ts-mw-54-issue-a)
(ts-factor-compare (ts-mw-pair 54 :issue-b t) (ts-mw-pair 54 :issue-b nil) ts-mw-54-issue-b)
(ts-factor-compare (ts-mw-pair 68 :issue-acc t) (ts-mw-pair 68 :issue-acc nil) ts-mw-68-issue-acc)
(ts-factor-compare (ts-mw-pair 68 :issue-a t) (ts-mw-pair 68 :issue-a nil) ts-mw-68-issue-a)
(ts-factor-compare (ts-mw-pair 68 :issue-b t) (ts-mw-pair 68 :issue-b nil) ts-mw-68-issue-b)
(ts-factor-compare (ts-mw-pair 72 :issue-acc t) (ts-mw-pair 72 :issue-acc nil) ts-mw-72-issue-acc)
(ts-factor-compare (ts-mw-pair 72 :issue-a t) (ts-mw-pair 72 :issue-a nil) ts-mw-72-issue-a)
(ts-factor-compare (ts-mw-pair 72 :issue-b t) (ts-mw-pair 72 :issue-b nil) ts-mw-72-issue-b)
(ts-factor-compare (ts-mw-pair 85 :issue-acc t) (ts-mw-pair 85 :issue-acc nil) ts-mw-85-issue-acc)
(ts-factor-compare (ts-mw-pair 85 :issue-a t) (ts-mw-pair 85 :issue-a nil) ts-mw-85-issue-a)
(ts-factor-compare (ts-mw-pair 85 :issue-b t) (ts-mw-pair 85 :issue-b nil) ts-mw-85-issue-b)
(ts-factor-compare (ts-mw-pair 99 :issue-acc t) (ts-mw-pair 99 :issue-acc nil) ts-mw-99-issue-acc)
(ts-factor-compare (ts-mw-pair 99 :issue-a t) (ts-mw-pair 99 :issue-a nil) ts-mw-99-issue-a)
(ts-factor-compare (ts-mw-pair 99 :issue-b t) (ts-mw-pair 99 :issue-b nil) ts-mw-99-issue-b)

(defconst *ts-mw-stages* '(:issue-acc :issue-a :issue-b :dsp :product :hold-acc :add :mac-hold-5 :mac-hold-6 :store))
(defun ts-mw-typed-p (pc site env)
 (case site (:issue-acc (unsigned-byte-p 40 (svex-eval (ts-mw-accumulator-input pc) env)))
  (:issue-b (unsigned-byte-p 16 (svex-eval (ts-mw-activation pc) env)))
  (:store (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :mac) env)))
  (otherwise (ts-head-arithmetic-known-fields-p (ts-head-arithmetic-data-used site) env))))
(defun ts-mw-live-p (pc site env)
 (and (member-equal pc *ts-mw-sites*) (member-equal site *ts-mw-stages*) (ts-factor-clock-p pc (ts-mw-age site) env)
    (implies (and (eq site :issue-acc) (equal pc 54)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))))
(local (defthmd ts-mw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-mw-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-mw-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-mw-known-equality ts-mw-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-mw-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-mw-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-mw-known-equality m5d-vg-all ts-mw-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-mw-width-is-a-natural
  (natp (ts-head-arithmetic-width field))
  :hints (("Goal" :in-theory (enable ts-head-arithmetic-width)))))

(local (defthmd ts-mw-known-width-enables-one-test
  (implies (unsigned-byte-p (ts-head-arithmetic-width field)
                            (svex-eval (ts-head-arithmetic-field field) env))
           (equal (svex-eval (ts-head-clock-sized (ts-head-arithmetic-width field)
                                                 (ts-head-arithmetic-field field)) env)
                  -1))
  :hints (("Goal"
           :use (ts-mw-width-is-a-natural
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width (ts-head-arithmetic-width field)) (form (ts-head-arithmetic-field field))))
           :in-theory (union-theories '(ts-head-clock-sized ts-head-clock-eval-constant-test (:e integerp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-mw-known-fields-enable-all-tests
  (implies (ts-head-arithmetic-known-fields-p fields env)
           (equal (svex-eval (ts-head-arithmetic-width-tests fields) env) -1))
  :hints (("Goal" :induct (ts-head-arithmetic-known-fields-p fields env)
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p ts-head-arithmetic-width-tests
                                        ts-mw-known-width-enables-one-test
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer member-equal
                                        (:e integerp) (:e equal) (:e member-equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))))


(local (defthmd ts-mw-qualified-inputs-select-the-data-transfer
 (implies (and (ts-mw-live-p pc site env) (ts-mw-typed-p pc site env)) (equal (svex-eval (ts-mw-guard pc site) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-mw-live-p ts-mw-guard ts-mw-issue-site-p ts-mw-age ts-mw-typed-p ts-mw-typed
     ts-gm-clock ts-factor-cursor ts-factor-clock-p ts-mw-sites-equality ts-mw-known-equality ts-mw-eval-bitand
     ts-product-clock-defined-size-makes-the-test-true ts-mw-known-fields-enable-all-tests m5d-vg-all ts-row-eval-of-integer
     ts-head-arithmetic-site-age member-equal endp car-cons cdr-cons (:e integer-listp) (:e member-equal) (:e car) (:e cdr)
     (:e consp) (:e endp) (:e natp) (:e integerp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-mw-shared-stages-use-the-same-checked-equation
 (implies (and (member-equal site *ts-mw-stages*) (not (ts-mw-issue-site-p site)))
  (equal (ts-mw-pair pc site actual) (ts-mw-pair 0 site actual)))
 :hints (("Goal" :in-theory (union-theories '(ts-mw-pair ts-mw-guard ts-mw-issue-site-p ts-mw-expected ts-mw-typed member-equal
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mw-each-stage-has-the-checked-result
 (implies (and (member-equal pc *ts-mw-sites*) (member-equal site *ts-mw-stages*))
   (equal (svex-eval (ts-mw-pair pc site t) env) (svex-eval (ts-mw-pair pc site nil) env)))
 :hints (("Goal" :cases ((ts-mw-issue-site-p site))
    :use ( ts-mw-11-issue-acc ts-mw-11-issue-a ts-mw-11-issue-b
          ts-mw-15-issue-acc ts-mw-15-issue-a ts-mw-15-issue-b
          ts-mw-19-issue-acc ts-mw-19-issue-a ts-mw-19-issue-b
          ts-mw-54-issue-acc ts-mw-54-issue-a ts-mw-54-issue-b
          ts-mw-68-issue-acc ts-mw-68-issue-a ts-mw-68-issue-b
          ts-mw-72-issue-acc ts-mw-72-issue-a ts-mw-72-issue-b
          ts-mw-85-issue-acc ts-mw-85-issue-a ts-mw-85-issue-b
          ts-mw-99-issue-acc ts-mw-99-issue-a ts-mw-99-issue-b
       ts-mw-0-dsp ts-mw-0-product ts-mw-0-hold-acc ts-mw-0-add ts-mw-0-mac-hold-5 ts-mw-0-mac-hold-6 ts-mw-0-store
       (:instance ts-mw-shared-stages-use-the-same-checked-equation (actual t))
       (:instance ts-mw-shared-stages-use-the-same-checked-equation (actual nil)))
  :in-theory (union-theories '(ts-mw-issue-site-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
                            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
 (implies (and (ts-mw-live-p pc site env) (ts-mw-typed-p pc site env))
  (equal (svex-eval (ts-mw-actual site) env) (svex-eval (ts-mw-expected pc site) env)))
 :hints (("Goal" :use (ts-mw-qualified-inputs-select-the-data-transfer ts-mw-each-stage-has-the-checked-result
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-mw-guard pc site)) (rhs (ts-mw-actual site)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-mw-guard pc site)) (rhs (ts-mw-expected pc site))))
  :in-theory (union-theories '(ts-mw-live-p ts-mw-pair ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Interpret the fitted bit-vector arithmetic as signed W10 times signed A16.
(local (defthmd ts-head-arithmetic-concat-with-zero-is-numeric
  (implies (and (natp width) (integerp word))
           (equal (4vec-concat width word 0) (loghead width word)))
  :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p bitops::logapp-of-j-0)))))

(local (defthmd ts-head-arithmetic-numerical-truncation
  (implies (and (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (s14-public-limit-term width form) env)
                  (loghead width (svex-eval form env))))
  :hints (("Goal" :use ((:instance ts-row-eval-constant-width-concat (low form) (high 0))
                        (:instance ts-head-arithmetic-concat-with-zero-is-numeric (word (svex-eval form env))))
           :in-theory (union-theories '(s14-public-limit-term ts-row-eval-of-integer (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-arithmetic-numerical-sign-extension
  (implies (and (posp width) (integerp (svex-eval form env)))
           (equal (svex-eval (svex-call 'signx (list width form)) env)
                  (logext width (svex-eval form env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))

(local (defthmd ts-head-arithmetic-numerical-add-and-multiply
  (implies (and (integerp (svex-eval lhs env)) (integerp (svex-eval rhs env)))
           (and (equal (svex-eval (svex-call '+ (list lhs rhs)) env)
                       (+ (svex-eval lhs env) (svex-eval rhs env)))
                (equal (svex-eval (svex-call '* (list lhs rhs)) env)
                       (* (svex-eval lhs env) (svex-eval rhs env)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-plus 4vec-times 4vec-p-when-integerp)))))

(local (fgl::def-fgl-thm ts-head-arithmetic-signed-inputs-survive-their-physical-widths
  (implies (integerp x)
           (and (equal (logext 27 (loghead 27 (logext 10 x))) (logext 10 x))
                (equal (logext 18 (loghead 18 (logext 16 x))) (logext 16 x))))
  :rule-classes nil))

(local (fgl::def-fgl-thm ts-head-arithmetic-fitting-product-survives-the-dsp-low-bits
  (implies (signed-byte-p 26 x)
           (equal (logext 26 (loghead 26 x)) x))
  :rule-classes nil))

(local (defthmd ts-head-arithmetic-w10-a16-product-fits-dsp-output
  (implies (and (integerp w) (integerp a))
           (signed-byte-p 26 (* (logext 10 w) (logext 16 a))))
  :hints (("Goal" :nonlinearp t
           :use ((:instance bitops::signed-byte-p-of-logext (acl2::size 10) (acl2::i w))
                 (:instance bitops::signed-byte-p-of-logext (acl2::size 16) (acl2::i a)))
           :in-theory (e/d (signed-byte-p integer-range-p) (logext))))))

(defthmd ts-mw-issue-loads-the-actual-dsp-input-registers
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (w (svex-eval (ts-head-arithmetic-field :weight) env))
         (a (svex-eval (ts-mw-activation pc) env)))
    (implies (and (bitp rst) (bitp rx) (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 2 env)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a))
             (and (equal (svex-eval (ts-head-arithmetic-field :a) after) (loghead 27 (logext 10 w)))
                  (equal (svex-eval (ts-head-arithmetic-field :b) after) (loghead 18 (logext 16 a))))))
  :hints (("Goal"
           :use ((:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :issue-a) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :issue-b) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :a))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :b)))
           :in-theory (union-theories '(ts-mw-typed-p ts-mw-live-p ts-mw-expected ts-mw-actual (:e ts-mw-age) ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference
                                        ts-head-arithmetic-sign-extend ts-head-arithmetic-numerical-sign-extension
                                        ts-head-arithmetic-numerical-truncation acl2::logext-type
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        (:e member-equal) (:e posp) (:e natp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-mw-captures-the-fitted-signed-product
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (acc (svex-eval (ts-head-arithmetic-field :acc) env)))
    (implies (and (bitp rst) (bitp rx) (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 3 env)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a) (unsigned-byte-p 40 acc)
                  (equal (svex-eval (ts-head-arithmetic-field :a) env) (loghead 27 (logext 10 w)))
                  (equal (svex-eval (ts-head-arithmetic-field :b) env) (loghead 18 (logext 16 a))))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :product) after))
                  (equal (svex-eval (ts-head-arithmetic-field :product) after)
                         (loghead 40 (* (logext 10 w) (logext 16 a))))
                  (equal (svex-eval (ts-head-arithmetic-field :acc) after) acc))))
  :hints (("Goal"
           :use ((:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :dsp) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :product) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :hold-acc) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :product))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :acc))
                 (:instance ts-head-arithmetic-signed-inputs-survive-their-physical-widths (x w))
                 (:instance ts-head-arithmetic-signed-inputs-survive-their-physical-widths (x a))
                 ts-head-arithmetic-w10-a16-product-fits-dsp-output
                 (:instance ts-head-arithmetic-fitting-product-survives-the-dsp-low-bits
                            (x (* (logext 10 w) (logext 16 a)))))
           :in-theory (union-theories '(ts-mw-typed-p ts-mw-live-p ts-mw-expected ts-mw-actual (:e ts-mw-age) ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference ts-head-arithmetic-sign-extend
                                        ts-head-arithmetic-numerical-sign-extension ts-head-arithmetic-numerical-truncation
                                        ts-head-arithmetic-numerical-add-and-multiply bitops::unsigned-byte-p-of-loghead
                                        acl2::logext-type acl2::loghead-type
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        (:e member-equal) (:e posp) (:e natp) (:e nfix) (:e <)
                                        (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-arithmetic-forty-bit-truncation-fits
  (unsigned-byte-p 40 (loghead 40 value))))

(local (defthm ts-head-arithmetic-word-equal-to-forty-bit-value-fits
  (implies (equal word (loghead 40 value))
           (unsigned-byte-p 40 word))
  :rule-classes ((:forward-chaining :trigger-terms ((equal word (loghead 40 value)))))))

(defthmd ts-mw-add-clock-saves-the-low-forty-bits
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (acc (svex-eval (ts-head-arithmetic-field :acc) env))
         (product (svex-eval (ts-head-arithmetic-field :product) env)))
    (implies (and (bitp rst) (bitp rx) (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 4 env)
                  (unsigned-byte-p 40 acc) (unsigned-byte-p 40 product))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :mac) after))
                  (equal (svex-eval (ts-head-arithmetic-field :mac) after)
                         (loghead 40 (+ acc product))))))
  :hints (("Goal"
           :use ((:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :add) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :mac)))
           :in-theory (union-theories '(ts-mw-typed-p ts-mw-live-p ts-mw-expected ts-mw-actual (:e ts-mw-age) ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference
                                        ts-head-arithmetic-numerical-truncation ts-head-arithmetic-numerical-add-and-multiply
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        ts-head-arithmetic-word-equal-to-forty-bit-value-fits
                                        (:e member-equal) (:e natp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-mw-mac-value-holds-from-add-to-store
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (mac (svex-eval (ts-head-arithmetic-field :mac) env)))
    (implies (and (bitp rst) (bitp rx) (member-equal pc *ts-mw-sites*)
                  (or (ts-factor-clock-p pc 5 env) (ts-factor-clock-p pc 6 env)) (unsigned-byte-p 40 mac))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :mac) after))
                  (equal (svex-eval (ts-head-arithmetic-field :mac) after) mac))))
  :hints (("Goal"
           :use ((:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :mac-hold-5) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                            (site :mac-hold-6) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :mac)))
           :in-theory (union-theories '(ts-mw-typed-p ts-mw-live-p ts-mw-expected ts-mw-actual (:e ts-mw-age) ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference member-equal
                                        (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))


(defthmd ts-mw-issue-loads-the-selected-accumulator
 (let* ((env (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (acc (svex-eval (ts-mw-accumulator-input pc) env)))
  (implies (and (bitp rst) (bitp rx) (ts-mw-live-p pc :issue-acc env)
                (unsigned-byte-p 40 acc))
     (equal (svex-eval (ts-head-arithmetic-field :acc) after) acc)))
 :hints (("Goal" :use ((:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage
                           (site :issue-acc) (env (ts-row-edge-env rst rx prior)))
                       (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :acc)))
    :in-theory (union-theories '(ts-mw-actual ts-mw-expected ts-mw-typed-p (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-mw-store-routes-the-held-sum
 (implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 7 env)
               (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :mac) env)))
   (equal (svex-eval (ts-head-score-word-form "head_score" 40) env)
          (svex-eval (ts-head-arithmetic-field :mac) env)))
 :hints (("Goal" :use ((:instance ts-mw-all-eight-trained-macs-implement-each-issued-arithmetic-stage (site :store)))
   :in-theory (union-theories '(ts-mw-typed-p ts-mw-live-p ts-mw-actual ts-mw-expected (:e ts-mw-age) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Follow the physical clocks from issue through retirement.
(local (defun ts-mw-count (n) (if (zp n) 0 (1+ (ts-mw-count (1- n))))))
(local (defthmd ts-mw-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-mw-count n) :in-theory (union-theories '((:induction ts-mw-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mw-next-index-plus-one
 (implies (natp i) (and (not (zp (1+ i))) (equal (1- (1+ i)) i)))))
(local (defthmd ts-mw-advance-one-index
 (implies (natp i)
   (equal (ts-row-state-after (ts-mp-state-at i pins prior) (list (car (nth i pins)) (cadr (nth i pins))))
          (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
  :use (ts-mw-next-index-plus-one)
  :in-theory (union-theories '(ts-head-clock-state-after-uses-the-two-pin-bits) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-head-arithmetic-forty-bit-sum-ignores-truncated-upper-product
  (implies (and (unsigned-byte-p 40 acc) (integerp product))
           (equal (loghead 40 (+ acc (loghead 40 product)))
                  (loghead 40 (+ acc product))))
  :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same
                                   (acl2::n 40) (acl2::x acc) (acl2::y product))
                         (:instance acl2::loghead-identity (acl2::size 40) (acl2::i acc)))
           :in-theory (disable loghead bitops::loghead-of-+-of-loghead-same)))))

(defthmd ts-mw-all-eight-instructions-route-the-signed-dot-product-step-to-the-store-bus
 (let* ((issue (ts-mp-env-at 2 pins prior))
        (weight (svex-eval (ts-head-arithmetic-field :weight) issue))
        (activation (svex-eval (ts-mw-activation pc) issue))
        (acc (svex-eval (ts-mw-accumulator-input pc) issue)))
  (implies (and (member-equal pc *ts-mw-sites*) (ts-ssm-window-p 8 pc pins prior)
           (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation) (unsigned-byte-p 40 acc)
           (implies (equal pc 54) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) issue))))
    (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior))
           (loghead 40 (+ acc (* (logext 10 weight) (logext 16 activation)))))))
 :hints (("Goal" :use ((:instance ts-mw-window-clock (i 2) (n 8))
    (:instance ts-mw-window-clock (i 3) (n 8))
    (:instance ts-mw-window-clock (i 4) (n 8))
    (:instance ts-mw-window-clock (i 5) (n 8))
    (:instance ts-mw-window-clock (i 6) (n 8))
    (:instance ts-mw-window-clock (i 7) (n 8))
    (:instance ts-mw-issue-loads-the-selected-accumulator
      (prior (ts-mp-state-at 2 pins prior))
      (rst (car (nth 2 pins))) (rx (cadr (nth 2 pins)))
      (next-rst (car (nth 3 pins))) (next-rx (cadr (nth 3 pins))))
    (:instance ts-mw-issue-loads-the-actual-dsp-input-registers
      (prior (ts-mp-state-at 2 pins prior))
      (rst (car (nth 2 pins))) (rx (cadr (nth 2 pins)))
      (next-rst (car (nth 3 pins))) (next-rx (cadr (nth 3 pins))))
    (:instance ts-mw-captures-the-fitted-signed-product
      (prior (ts-mp-state-at 3 pins prior))
      (rst (car (nth 3 pins))) (rx (cadr (nth 3 pins)))
      (next-rst (car (nth 4 pins))) (next-rx (cadr (nth 4 pins)))
      (w (svex-eval (ts-head-arithmetic-field :weight) (ts-mp-env-at 2 pins prior))) (a (svex-eval (ts-mw-activation pc) (ts-mp-env-at 2 pins prior))))
    (:instance ts-mw-add-clock-saves-the-low-forty-bits
      (prior (ts-mp-state-at 4 pins prior))
      (rst (car (nth 4 pins))) (rx (cadr (nth 4 pins)))
      (next-rst (car (nth 5 pins))) (next-rx (cadr (nth 5 pins))))
    (:instance ts-mw-mac-value-holds-from-add-to-store
      (prior (ts-mp-state-at 5 pins prior))
      (rst (car (nth 5 pins))) (rx (cadr (nth 5 pins)))
      (next-rst (car (nth 6 pins))) (next-rx (cadr (nth 6 pins))))
    (:instance ts-mw-mac-value-holds-from-add-to-store
      (prior (ts-mp-state-at 6 pins prior))
      (rst (car (nth 6 pins))) (rx (cadr (nth 6 pins)))
      (next-rst (car (nth 7 pins))) (next-rx (cadr (nth 7 pins))))
    (:instance ts-mw-store-routes-the-held-sum (env (ts-mp-env-at 7 pins prior))))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-bits-p ts-qn-env ts-mw-live-p
           ts-mw-advance-one-index ts-head-arithmetic-forty-bit-sum-ignores-truncated-upper-product
           ts-head-arithmetic-forty-bit-truncation-fits acl2::logext-type (:e natp) (:e <)
           (:e equal) (:e member-equal) (:e ts-mw-age) (:e binary-+))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
