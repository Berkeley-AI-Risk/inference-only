(in-package "SV")
(include-book "fitted-logit-origin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-head-arithmetic-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-head-arithmetic-contact (name)
  (let* ((params (caddr (ts-machine-tables)))
         (env (acons "core_clk" 0 (s14-public-quote-env params))))
    (with-fast-alist env
      (svex-rewrite-top (svex-compose (svex-lookup name *ts-head-arithmetic-contact-table*) env)))))

(defun ts-head-arithmetic-word-bits (field bit left)
  (if (zp left) nil
    (cons (ts-head-arithmetic-contact (ts-head-score-contact-name field bit))
          (ts-head-arithmetic-word-bits field (1+ bit) (1- left)))))

(defun ts-head-arithmetic-word-form (field width)
  (svex-rewrite-top (ts-row-pack-bits (ts-head-arithmetic-word-bits field 0 width))))

(defun ts-head-arithmetic-register (field)
  (case field
    (:a (ts-head-arithmetic-dsp "ina_reg_sync"))
    (:b (ts-head-arithmetic-dsp "inb_reg_sync"))
    (:acc '("core" . "accumulator"))
    (otherwise '("core" . "product"))))

(defun ts-head-arithmetic-width (field)
  (case field (:a 27) (:b 18) (:weight 10) (:norm 16) (:trained 26) (otherwise 40)))

(defun ts-head-arithmetic-field (field)
  (case field
    (:weight (ts-head-arithmetic-word-form "head_weight" 10))
    (:norm (ts-head-arithmetic-word-form "head_norm" 16))
    (:trained (ts-head-arithmetic-word-form "head_trained" 26))
    (:mac (ts-head-score-mac-form))
    (otherwise (s14-public-limit-term (ts-head-arithmetic-width field)
                 (svex-var (s14-public-register-key (ts-head-arithmetic-register field)))))))

(defconst *ts-head-arithmetic-registers*
  (append (list (ts-head-arithmetic-register :a) (ts-head-arithmetic-register :b)
                (ts-head-arithmetic-register :acc) (ts-head-arithmetic-register :product))
          '(("core" . "mac_value_0") "mac_value")))

(defun ts-head-arithmetic-register-updates ()
  (ts-head-clock-register-updates *ts-head-arithmetic-registers*))

(defun ts-head-arithmetic-next (field)
  (svex-compose (ts-head-arithmetic-field field) (ts-head-arithmetic-register-updates)))

(defun ts-head-arithmetic-site-age (site)
  (case site
    ((:issue-a :issue-b) 2)
    ((:product :dsp :hold-acc) 3)
    (:add 4)
    (:mac-hold-5 5)
    (:mac-hold-6 6)
    (otherwise 7)))

(defun ts-head-arithmetic-data-used (site)
  (case site
    (:issue-a '(:weight))
    (:issue-b '(:norm))
    (:product '(:trained))
    (:dsp '(:a :b))
    (:hold-acc '(:acc))
    (:add '(:acc :product))
    (otherwise '(:mac))))

(defun ts-head-arithmetic-known-fields-p (fields env)
  (if (endp fields) t
    (and (unsigned-byte-p (ts-head-arithmetic-width (car fields))
                          (svex-eval (ts-head-arithmetic-field (car fields)) env))
         (ts-head-arithmetic-known-fields-p (cdr fields) env))))

(defun ts-head-arithmetic-width-tests (fields)
  (if (endp fields) -1
    (svex-call 'bitand
               (list (ts-head-clock-sized (ts-head-arithmetic-width (car fields))
                                          (ts-head-arithmetic-field (car fields)))
                     (ts-head-arithmetic-width-tests (cdr fields))))))

(defun ts-head-arithmetic-site-gate (site)
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-head-clock-field :age) (ts-head-arithmetic-site-age site)))
                   (ts-head-arithmetic-width-tests (ts-head-arithmetic-data-used site)))))

(defun ts-head-arithmetic-site-term (site form)
  (svex-call '?* (list (ts-head-arithmetic-site-gate site) form 0)))

(defun ts-head-arithmetic-hardware (site)
  (case site
    (:issue-a (ts-head-arithmetic-next :a))
    (:issue-b (ts-head-arithmetic-next :b))
    (:dsp (ts-head-arithmetic-field :trained))
    (:product (ts-head-arithmetic-next :product))
    (:hold-acc (ts-head-arithmetic-next :acc))
    (:store-low (ts-head-entry-logit-data 0))
    (:store-high (ts-head-entry-logit-data 1))
    (otherwise (ts-head-arithmetic-next :mac))))

(defun ts-head-arithmetic-sign-extend (field width)
  (svex-call 'signx (list width (ts-head-arithmetic-field field))))

(defun ts-head-arithmetic-reference (site)
  (case site
    (:issue-a (s14-public-limit-term 27 (ts-head-arithmetic-sign-extend :weight 10)))
    (:issue-b (s14-public-limit-term 18 (ts-head-arithmetic-sign-extend :norm 16)))
    (:dsp (s14-public-limit-term 26
            (svex-call '* (list (ts-head-arithmetic-sign-extend :a 27)
                                (ts-head-arithmetic-sign-extend :b 18)))))
    (:product (s14-public-limit-term 40 (ts-head-arithmetic-sign-extend :trained 26)))
    (:hold-acc (ts-head-arithmetic-field :acc))
    (:add (s14-public-limit-term 40
            (svex-call '+ (list (ts-head-arithmetic-field :acc) (ts-head-arithmetic-field :product)))))
    (:store-low (svex-call 'partsel (list 0 32 (ts-head-arithmetic-field :mac))))
    (:store-high (svex-call 'partsel (list 32 8 (ts-head-arithmetic-field :mac))))
    (otherwise (ts-head-arithmetic-field :mac))))

(defun ts-head-arithmetic-hardware-test (site)
  (ts-head-arithmetic-site-term site (ts-head-arithmetic-hardware site)))

(defun ts-head-arithmetic-reference-test (site)
  (ts-head-arithmetic-site-term site (ts-head-arithmetic-reference site)))

(defmacro ts-head-arithmetic-check (site name)
  `(ts-head-clock-check (ts-head-arithmetic-hardware-test ,site)
                       (ts-head-arithmetic-reference-test ,site) ,name))

(ts-head-arithmetic-check :store-low ts-head-arithmetic-data-reaches-the-low-logit-bank)
(ts-head-arithmetic-check :store-high ts-head-arithmetic-data-reaches-the-high-logit-bank)
(ts-head-arithmetic-check :add ts-head-arithmetic-age-four-uses-the-fitted-adder)
(ts-head-arithmetic-check :mac-hold-5 ts-head-arithmetic-mac-holds-at-age-five)
(ts-head-arithmetic-check :mac-hold-6 ts-head-arithmetic-mac-holds-at-age-six)
(ts-head-arithmetic-check :hold-acc ts-head-arithmetic-accumulator-holds-at-age-three)
(ts-head-arithmetic-check :product ts-head-arithmetic-age-three-captures-the-dsp-product)
(ts-head-arithmetic-check :issue-a ts-head-arithmetic-age-two-loads-the-weight)
(ts-head-arithmetic-check :issue-b ts-head-arithmetic-age-two-loads-the-activation)
(ts-head-arithmetic-check :dsp ts-head-arithmetic-dsp-computes-the-signed-product)

(local (defthmd ts-head-arithmetic-width-is-a-natural
  (natp (ts-head-arithmetic-width field))
  :hints (("Goal" :in-theory (enable ts-head-arithmetic-width)))))

(local (defthmd ts-head-arithmetic-known-width-enables-one-test
  (implies (unsigned-byte-p (ts-head-arithmetic-width field)
                            (svex-eval (ts-head-arithmetic-field field) env))
           (equal (svex-eval (ts-head-clock-sized (ts-head-arithmetic-width field)
                                                 (ts-head-arithmetic-field field)) env)
                  -1))
  :hints (("Goal"
           :use (ts-head-arithmetic-width-is-a-natural
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width (ts-head-arithmetic-width field)) (form (ts-head-arithmetic-field field))))
           :in-theory (union-theories '(ts-head-clock-sized ts-head-clock-eval-constant-test (:e integerp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-head-arithmetic-known-fields-enable-all-tests
  (implies (ts-head-arithmetic-known-fields-p fields env)
           (equal (svex-eval (ts-head-arithmetic-width-tests fields) env) -1))
  :hints (("Goal" :induct (ts-head-arithmetic-known-fields-p fields env)
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p ts-head-arithmetic-width-tests
                                        ts-head-arithmetic-known-width-enables-one-test
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer member-equal
                                        (:e integerp) (:e equal) (:e member-equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))))

(local (defthmd ts-head-arithmetic-site-age-is-an-integer
  (integerp (ts-head-arithmetic-site-age site))
  :hints (("Goal" :in-theory (enable ts-head-arithmetic-site-age)))))

(local (defthmd ts-head-arithmetic-site-selects-its-expression
  (implies (and (equal (svex-eval (ts-head-clock-field :age) env) (ts-head-arithmetic-site-age site))
                (ts-head-arithmetic-known-fields-p (ts-head-arithmetic-data-used site) env))
           (equal (svex-eval (ts-head-arithmetic-site-term site form) env) (svex-eval form env)))
  :hints (("Goal" :use (ts-head-arithmetic-site-age-is-an-integer
                        (:instance ts-head-arithmetic-known-fields-enable-all-tests
                                   (fields (ts-head-arithmetic-data-used site))))
           :in-theory (union-theories '(ts-head-arithmetic-site-gate ts-head-arithmetic-site-term
                                        ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-and
                                        ts-head-clock-eval-boolean-mux member-equal
                                        (:e equal) (:e member-equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-head-arithmetic-guarded-equations-hold
  (implies (and (ts-head-clock-live-mac-p env)
                (member-equal site '(:issue-a :issue-b :dsp :product :hold-acc :add :mac-hold-5 :mac-hold-6
                                     :store-low :store-high)))
           (equal (svex-eval (ts-head-arithmetic-hardware-test site) env)
                  (svex-eval (ts-head-arithmetic-reference-test site) env)))
  :hints (("Goal" :use (ts-head-arithmetic-data-reaches-the-low-logit-bank
                        ts-head-arithmetic-data-reaches-the-high-logit-bank ts-head-arithmetic-age-four-uses-the-fitted-adder
                        ts-head-arithmetic-mac-holds-at-age-five ts-head-arithmetic-mac-holds-at-age-six
                        ts-head-arithmetic-accumulator-holds-at-age-three
                        ts-head-arithmetic-age-three-captures-the-dsp-product ts-head-arithmetic-age-two-loads-the-weight
                        ts-head-arithmetic-age-two-loads-the-activation ts-head-arithmetic-dsp-computes-the-signed-product)
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-arithmetic-observation-at-a-live-site
  (implies (and (ts-head-clock-live-mac-p env)
                (member-equal site '(:issue-a :issue-b :dsp :product :hold-acc :add :mac-hold-5 :mac-hold-6
                                     :store-low :store-high))
                (equal (svex-eval (ts-head-clock-field :age) env) (ts-head-arithmetic-site-age site))
                (ts-head-arithmetic-known-fields-p (ts-head-arithmetic-data-used site) env))
           (equal (svex-eval (ts-head-arithmetic-hardware site) env)
                  (svex-eval (ts-head-arithmetic-reference site) env)))
  :hints (("Goal"
           :use (ts-head-arithmetic-guarded-equations-hold
                 (:instance ts-head-arithmetic-site-selects-its-expression (form (ts-head-arithmetic-hardware site)))
                 (:instance ts-head-arithmetic-site-selects-its-expression (form (ts-head-arithmetic-reference site))))
           :in-theory (union-theories '(ts-head-arithmetic-hardware-test ts-head-arithmetic-reference-test)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-arithmetic-register-inventory
  (let* ((key (s14-public-register-key name))
         (updates (ts-head-arithmetic-register-updates)))
    (implies (member-equal name *ts-head-arithmetic-registers*)
             (and (not (equal key "service_rst_n"))
                  (not (equal key "uart_rx_d"))
                  (equal (svar-fix key) key)
                  (not (svex-env-boundp key (caddr (ts-machine-tables))))
                  (equal (svex-lookup key updates) (ts-row-fitted-state-form name))
                  (svex-lookup key updates))))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e member-equal) (:e consp) (:e car)
                                               (:e cdr) (:e equal) (:e ts-machine-tables)
                                               (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix)
                                               (:e ts-head-arithmetic-register-updates) (:e svex-lookup)
                                               (:e ts-row-fitted-state-form))
                                             (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defun ts-head-arithmetic-computed-state (env)
  (append (svex-alist-eval (ts-head-arithmetic-register-updates) env) env))

(local (defthmd ts-head-arithmetic-register-is-observed-at-the-next-edge
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (key (s14-public-register-key name)))
    (implies (and (bitp rst) (bitp rx) (member-equal name *ts-head-arithmetic-registers*))
             (equal (svex-env-lookup key after)
                    (svex-env-lookup key (ts-head-arithmetic-computed-state before)))))
  :hints (("Goal"
           :use (ts-head-arithmetic-register-inventory ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-head-arithmetic-computed-state ts-row-edge-env s14-public-base-env
                                        ts-row-lookup-of-binding svex-env-lookup-of-append svex-env-lookup-of-svex-alist-eval
                                        svex-env-boundp-of-svex-alist-eval ts-row-state-after
                                        (:e svar-p) car-cons cdr-cons mv-nth (:e mv-nth))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-arithmetic-register-subset-agrees-after-the-edge
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (subsetp-equal names *ts-head-arithmetic-registers*))
             (svex-envs-agree (ts-head-clock-register-keys names) after
                              (ts-head-arithmetic-computed-state before))))
  :hints (("Goal" :induct (ts-head-clock-register-keys names)
           :in-theory (union-theories '(ts-head-clock-register-keys svex-envs-agree subsetp-equal
                                        car-cons cdr-cons ts-head-arithmetic-register-is-observed-at-the-next-edge)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors)))))

(local (defthmd ts-head-arithmetic-field-uses-the-listed-registers
  (implies (member-equal field '(:a :b :acc :product :mac))
           (subsetp-equal (svarlist-fix (svex-vars (ts-head-arithmetic-field field)))
                          (svarlist-fix (ts-head-clock-register-keys *ts-head-arithmetic-registers*))))
  :hints (("Goal" :cases ((equal field :a) (equal field :b) (equal field :acc) (equal field :product))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e consp) (:e car) (:e cdr)
                                        (:e ts-head-arithmetic-field) (:e ts-head-clock-register-keys)
                                        (:e svex-vars) (:e svarlist-fix) (:e subsetp-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-arithmetic-next-is-observed-after-the-fitted-clock
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (member-equal field '(:a :b :acc :product :mac)))
             (equal (svex-eval (ts-head-arithmetic-field field) after)
                    (svex-eval (ts-head-arithmetic-next field) before))))
  :hints (("Goal"
           :use (ts-head-arithmetic-field-uses-the-listed-registers
                 (:instance ts-head-arithmetic-register-subset-agrees-after-the-edge
                            (names *ts-head-arithmetic-registers*))
                 (:instance svex-envs-agree-when-subset
                            (vars (ts-head-clock-register-keys *ts-head-arithmetic-registers*))
                            (vars2 (svex-vars (ts-head-arithmetic-field field)))
                            (x (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                            (y (ts-head-arithmetic-computed-state (ts-row-edge-env rst rx prior))))
                 (:instance svex-eval-when-envs-agree
                            (x (ts-head-arithmetic-field field))
                            (env1 (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                            (env2 (ts-head-arithmetic-computed-state (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-head-arithmetic-next ts-head-arithmetic-computed-state
                                        svex-eval-of-svex-compose (:e subsetp-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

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

(local (defthmd ts-head-arithmetic-numerical-slice
  (implies (and (natp start) (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (svex-call 'partsel (list start width form)) env)
                  (loghead width (logtail start (svex-eval form env)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))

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

(defthmd ts-head-arithmetic-issue-loads-the-actual-dsp-input-registers
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (w (svex-eval (ts-head-arithmetic-field :weight) env))
         (a (svex-eval (ts-head-arithmetic-field :norm) env)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 2)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a))
             (and (equal (svex-eval (ts-head-arithmetic-field :a) after) (loghead 27 (logext 10 w)))
                  (equal (svex-eval (ts-head-arithmetic-field :b) after) (loghead 18 (logext 16 a))))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :issue-a) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :issue-b) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :a))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :b)))
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference
                                        ts-head-arithmetic-sign-extend ts-head-arithmetic-numerical-sign-extension
                                        ts-head-arithmetic-numerical-truncation acl2::logext-type
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        (:e member-equal) (:e posp) (:e natp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-arithmetic-captures-the-fitted-signed-product
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (acc (svex-eval (ts-head-arithmetic-field :acc) env)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 3)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a) (unsigned-byte-p 40 acc)
                  (equal (svex-eval (ts-head-arithmetic-field :a) env) (loghead 27 (logext 10 w)))
                  (equal (svex-eval (ts-head-arithmetic-field :b) env) (loghead 18 (logext 16 a))))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :product) after))
                  (equal (svex-eval (ts-head-arithmetic-field :product) after)
                         (loghead 40 (* (logext 10 w) (logext 16 a))))
                  (equal (svex-eval (ts-head-arithmetic-field :acc) after) acc))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :dsp) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :product) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :hold-acc) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :product))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :acc))
                 (:instance ts-head-arithmetic-signed-inputs-survive-their-physical-widths (x w))
                 (:instance ts-head-arithmetic-signed-inputs-survive-their-physical-widths (x a))
                 ts-head-arithmetic-w10-a16-product-fits-dsp-output
                 (:instance ts-head-arithmetic-fitting-product-survives-the-dsp-low-bits
                            (x (* (logext 10 w) (logext 16 a)))))
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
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

(defthmd ts-head-arithmetic-add-clock-saves-the-low-forty-bits
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (acc (svex-eval (ts-head-arithmetic-field :acc) env))
         (product (svex-eval (ts-head-arithmetic-field :product) env)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 4)
                  (unsigned-byte-p 40 acc) (unsigned-byte-p 40 product))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :mac) after))
                  (equal (svex-eval (ts-head-arithmetic-field :mac) after)
                         (loghead 40 (+ acc product))))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :add) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :mac)))
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference
                                        ts-head-arithmetic-numerical-truncation ts-head-arithmetic-numerical-add-and-multiply
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        ts-head-arithmetic-word-equal-to-forty-bit-value-fits
                                        (:e member-equal) (:e natp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-arithmetic-mac-value-holds-from-add-to-store
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (age (svex-eval (ts-head-clock-field :age) env))
         (mac (svex-eval (ts-head-arithmetic-field :mac) env)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env)
                  (member-equal age '(5 6)) (unsigned-byte-p 40 mac))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-arithmetic-field :mac) after))
                  (equal (svex-eval (ts-head-arithmetic-field :mac) after) mac))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :mac-hold-5) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-observation-at-a-live-site
                            (site :mac-hold-6) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-arithmetic-next-is-observed-after-the-fitted-clock (field :mac)))
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference member-equal
                                        (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-arithmetic-store-routes-the-mac-word-to-both-banks
  (let ((mac (svex-eval (ts-head-arithmetic-field :mac) env)))
    (implies (and (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 7)
                  (unsigned-byte-p 40 mac))
             (and (equal (svex-eval (ts-logit-enabled 0 t) env) 1)
                  (equal (svex-eval (ts-logit-enabled 1 t) env) 1)
                  (equal (svex-eval (ts-head-entry-logit-data 0) env) (loghead 32 mac))
                  (equal (svex-eval (ts-head-entry-logit-data 1) env) (loghead 8 (logtail 32 mac))))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-observation-at-a-live-site (site :store-low))
                 (:instance ts-head-arithmetic-observation-at-a-live-site (site :store-high))
                 (:instance ts-logit-live-mac-uses-its-indexed-physical-memory-ports (plane 0) (writep t))
                 (:instance ts-logit-live-mac-uses-its-indexed-physical-memory-ports (plane 1) (writep t)))
           :in-theory (union-theories '(ts-head-arithmetic-known-fields-p (:e ts-head-arithmetic-site-age)
                                        (:e ts-head-arithmetic-data-used) (:e ts-head-arithmetic-width)
                                        ts-head-arithmetic-hardware ts-head-arithmetic-reference
                                        ts-head-arithmetic-numerical-slice bitops::logtail-of-0-i
                                        (:forward-chaining acl2::unsigned-byte-p-forward)
                                        acl2::ifix-when-integerp
                                        (:e booleanp) (:e member-equal) (:e natp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-arithmetic-slot-state (clock pins prior)
  (if (zp clock) prior
    (ts-row-state-after (ts-head-arithmetic-slot-state (1- clock) pins prior)
                        (nth (1- clock) pins))))

(defun ts-head-arithmetic-slot-env (clock pins prior)
  (let ((sample (nth clock pins)))
    (ts-row-edge-env (car sample) (cadr sample) (ts-head-arithmetic-slot-state clock pins prior))))

(defun ts-head-arithmetic-slot-live-at (clock pins prior)
  (let ((sample (nth clock pins))
        (env (ts-head-arithmetic-slot-env clock pins prior)))
    (and (bitp (car sample)) (bitp (cadr sample))
         (ts-head-clock-live-mac-p env)
         (equal (svex-eval (ts-head-clock-field :age) env) (+ 2 clock)))))

(defund ts-head-arithmetic-live-slot-p (pins prior)
  (and (ts-head-arithmetic-slot-live-at 0 pins prior)
       (ts-head-arithmetic-slot-live-at 1 pins prior)
       (ts-head-arithmetic-slot-live-at 2 pins prior)
       (ts-head-arithmetic-slot-live-at 3 pins prior)
       (ts-head-arithmetic-slot-live-at 4 pins prior)
       (ts-head-arithmetic-slot-live-at 5 pins prior)))

(local (defthmd ts-head-arithmetic-next-clock-is-positive
  (implies (natp clock)
           (and (not (zp (1+ clock))) (equal (1- (1+ clock)) clock)))))

(local (defthmd ts-head-arithmetic-one-slot-clock-advances-the-state
  (implies (natp clock)
           (equal (ts-row-state-after (ts-head-arithmetic-slot-state clock pins prior)
                                      (list (car (nth clock pins)) (cadr (nth clock pins))))
                  (ts-head-arithmetic-slot-state (1+ clock) pins prior)))
  :hints (("Goal" :expand ((ts-head-arithmetic-slot-state (1+ clock) pins prior))
           :use ts-head-arithmetic-next-clock-is-positive
           :in-theory (union-theories '(ts-head-clock-state-after-uses-the-two-pin-bits)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-arithmetic-forty-bit-sum-ignores-truncated-upper-product
  (implies (and (unsigned-byte-p 40 acc) (integerp product))
           (equal (loghead 40 (+ acc (loghead 40 product)))
                  (loghead 40 (+ acc product))))
  :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same
                                   (acl2::n 40) (acl2::x acc) (acl2::y product))
                         (:instance acl2::loghead-identity (acl2::size 40) (acl2::i acc)))
           :in-theory (disable loghead bitops::loghead-of-+-of-loghead-same)))))

(defthmd ts-head-arithmetic-complete-slot-stores-the-signed-dot-step
  (let* ((issue (ts-head-arithmetic-slot-env 0 pins prior))
         (capture (ts-head-arithmetic-slot-env 1 pins prior))
         (store (ts-head-arithmetic-slot-env 5 pins prior))
         (w (svex-eval (ts-head-arithmetic-field :weight) issue))
         (a (svex-eval (ts-head-arithmetic-field :norm) issue))
         (acc (svex-eval (ts-head-arithmetic-field :acc) capture))
         (sum (loghead 40 (+ acc (* (logext 10 w) (logext 16 a))))))
    (implies (and (ts-head-arithmetic-live-slot-p pins prior)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a) (unsigned-byte-p 40 acc))
             (and (equal (svex-eval (ts-logit-enabled 0 t) store) 1)
                  (equal (svex-eval (ts-logit-enabled 1 t) store) 1)
                  (equal (svex-eval (ts-head-entry-logit-data 0) store) (loghead 32 sum))
                  (equal (svex-eval (ts-head-entry-logit-data 1) store) (loghead 8 (logtail 32 sum))))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-issue-loads-the-actual-dsp-input-registers
                            (prior (ts-head-arithmetic-slot-state 0 pins prior))
                            (rst (car (nth 0 pins))) (rx (cadr (nth 0 pins)))
                            (next-rst (car (nth 1 pins))) (next-rx (cadr (nth 1 pins))))
                 (:instance ts-head-arithmetic-captures-the-fitted-signed-product
                            (prior (ts-head-arithmetic-slot-state 1 pins prior))
                            (rst (car (nth 1 pins))) (rx (cadr (nth 1 pins)))
                            (next-rst (car (nth 2 pins))) (next-rx (cadr (nth 2 pins)))
                            (w (svex-eval (ts-head-arithmetic-field :weight) (ts-head-arithmetic-slot-env 0 pins prior)))
                            (a (svex-eval (ts-head-arithmetic-field :norm) (ts-head-arithmetic-slot-env 0 pins prior))))
                 (:instance ts-head-arithmetic-add-clock-saves-the-low-forty-bits
                            (prior (ts-head-arithmetic-slot-state 2 pins prior))
                            (rst (car (nth 2 pins))) (rx (cadr (nth 2 pins)))
                            (next-rst (car (nth 3 pins))) (next-rx (cadr (nth 3 pins))))
                 (:instance ts-head-arithmetic-mac-value-holds-from-add-to-store
                            (prior (ts-head-arithmetic-slot-state 3 pins prior))
                            (rst (car (nth 3 pins))) (rx (cadr (nth 3 pins)))
                            (next-rst (car (nth 4 pins))) (next-rx (cadr (nth 4 pins))))
                 (:instance ts-head-arithmetic-mac-value-holds-from-add-to-store
                            (prior (ts-head-arithmetic-slot-state 4 pins prior))
                            (rst (car (nth 4 pins))) (rx (cadr (nth 4 pins)))
                            (next-rst (car (nth 5 pins))) (next-rx (cadr (nth 5 pins))))
                 (:instance ts-head-arithmetic-store-routes-the-mac-word-to-both-banks
                            (env (ts-head-arithmetic-slot-env 5 pins prior))))
           :in-theory (union-theories '(ts-head-arithmetic-live-slot-p ts-head-arithmetic-slot-env
                                        ts-head-arithmetic-slot-live-at ts-head-arithmetic-one-slot-clock-advances-the-state
                                        ts-head-arithmetic-forty-bit-sum-ignores-truncated-upper-product
                                        ts-head-arithmetic-forty-bit-truncation-fits acl2::logext-type
                                        (:e member-equal) (:e natp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
