(in-package "SV")
(include-book "fitted-head-score-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-head-clock-field (field)
  (case field
    (:pc (ts-head-score-word-form "head_pc" 8))
    (:age (ts-head-score-word-form "head_age" 7))
    (:column (ts-head-score-word-form "head_column" 8))
    (:row (ts-head-score-index-form))
    (:busy (ts-control-core-busy-form))
    (otherwise (ts-head-score-contact "head_fault"))))

(defun ts-head-clock-control-word ()
  (svex-call 'concat (list 8 (ts-head-clock-field :pc)
                          (ts-row-pack-bits (list (ts-head-clock-field :busy)
                                                 (ts-head-clock-field :fault)
                                                 (ts-control-cancel-form))))))

(defund ts-head-clock-live-mac-p (env)
  (and (equal (svex-eval (ts-head-clock-control-word) env) 355)
       (unsigned-byte-p 3 (svex-eval (ts-head-clock-field :age) env))
       (unsigned-byte-p 6 (svex-eval (ts-head-clock-field :column) env))
       (unsigned-byte-p 9 (svex-eval (ts-head-clock-field :row) env))))

(defun ts-head-clock-sized (width form)
  (svex-call '=== (list (s14-public-unsigned-check width form) -1)))

(defun ts-head-clock-guard ()
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-head-clock-control-word) 355))
                   (svex-call 'bitand
                              (list (ts-head-clock-sized 3 (ts-head-clock-field :age))
                                    (svex-call 'bitand
                                               (list (ts-head-clock-sized 6 (ts-head-clock-field :column))
                                                     (ts-head-clock-sized 9 (ts-head-clock-field :row)))))))))

(defun ts-head-clock-guarded (form)
  (svex-call '?* (list (ts-head-clock-guard) form 0)))

(defconst *ts-head-clock-registers*
  '("core_busy" ("core" . "pc") ("core" . "age") ("core" . "fault")
    "weight_ii" ("core" . "weight_jj_0") "weight_jj"))

(defun ts-head-clock-register-updates (names)
  (if (endp names) nil
    (cons (cons (s14-public-register-key (car names)) (ts-row-fitted-state-form (car names)))
          (ts-head-clock-register-updates (cdr names)))))

(defun ts-head-clock-next-field (field)
  (svex-compose (ts-head-clock-field field) (ts-head-clock-register-updates *ts-head-clock-registers*)))

(defun ts-head-clock-column-end ()
  (svex-call '=== (list (ts-head-clock-field :age) 7)))

(defun ts-head-clock-row-end ()
  (svex-call 'bitand (list (ts-head-clock-column-end)
                          (svex-call '=== (list (ts-head-clock-field :column) 63)))))

(defun ts-head-clock-terminal ()
  (svex-call 'bitand (list (ts-head-clock-row-end) (svex-call '=== (list (ts-head-clock-field :row) 511)))))

(defun ts-head-clock-increment (width form)
  (s14-public-limit-term width (svex-call '+ (list form 1))))

(defun ts-head-clock-reference-next (field)
  (case field
    (:pc 99)
    (:age (svex-call '?* (list (ts-head-clock-column-end) 0
                              (ts-head-clock-increment 3 (ts-head-clock-field :age)))))
    (:column (svex-call '?* (list (ts-head-clock-column-end)
                                 (ts-head-clock-increment 6 (ts-head-clock-field :column))
                                 (ts-head-clock-field :column))))
    (:row (svex-call '?* (list (ts-head-clock-row-end)
                              (ts-head-clock-increment 9 (ts-head-clock-field :row))
                              (ts-head-clock-field :row))))
    (:busy (svex-call '?* (list (ts-head-clock-terminal) 0 1)))
    (otherwise 0)))

(defun ts-head-clock-reference-score-strobe ()
  (svex-call '?* (list (ts-head-clock-row-end) 1 0)))

(local (defthmd ts-head-clock-width-and-control-make-the-guard-true
  (implies (and (equal (svex-eval flags env) 355)
                (unsigned-byte-p 3 (svex-eval age env))
                (unsigned-byte-p 6 (svex-eval col env))
                (unsigned-byte-p 9 (svex-eval row env)))
           (equal (svex-eval
                   (svex-call 'bitand
                              (list (svex-call '=== (list flags 355))
                                    (svex-call 'bitand
                                               (list (ts-head-clock-sized 3 age)
                                                     (svex-call 'bitand
                                                                (list (ts-head-clock-sized 6 col)
                                                                      (ts-head-clock-sized 9 row)))))))
                   env) -1))
  :hints (("Goal" :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 3) (form age))
                        (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 6) (form col))
                        (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 9) (form row)))
           :in-theory (e/d (ts-head-clock-sized svex-eval svexlist-eval svex-apply 4vec-=== 4vec-bitand)
                            (s14-public-unsigned-check (tau-system)))
           :do-not-induct t))))

(defthmd ts-head-clock-live-mac-selects-the-guarded-term
  (implies (ts-head-clock-live-mac-p env)
           (equal (svex-eval (ts-head-clock-guarded form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-head-clock-width-and-control-make-the-guard-true
                                   (flags (ts-head-clock-control-word)) (age (ts-head-clock-field :age))
                                   (col (ts-head-clock-field :column)) (row (ts-head-clock-field :row)))
                        (:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-head-clock-guard))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-clock-guarded ts-head-clock-guard)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-clock-prove-equation (actual expected actual-term expected-term name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-head-clock-guarded actual))
       (rhs (ts-head-clock-guarded expected))
       (- (cw "Checking fitted head clock equation ~x0.~%" name))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(defthmd ,name
        (implies (ts-head-clock-live-mac-p env)
                 (equal (svex-eval ,actual-term env) (svex-eval ,expected-term env)))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-head-clock-guarded ,actual-term))
                                  (rhs (ts-head-clock-guarded ,expected-term))
                                  (masks nil) (proof ',proof))
                        (:instance ts-head-clock-live-mac-selects-the-guarded-term (form ,actual-term))
                        (:instance ts-head-clock-live-mac-selects-the-guarded-term (form ,expected-term)))
                 :in-theory (union-theories '((:e ,(car actual-term)) (:e ,(car expected-term))
                                              (:e ts-head-clock-guarded) (:e s14-public-bit-difference)
                                              (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                              ts-sampler-no-masks-allow-any-environment)
                                            (theory 'minimal-theory))
                 :do-not '(preprocess)
                 :do-not-induct t))))))

(defmacro ts-head-clock-check (actual expected name)
  `(make-event (ts-head-clock-prove-equation ,actual ,expected ',actual ',expected ',name state)))

(ts-head-clock-check (ts-head-clock-next-field :pc) (ts-head-clock-reference-next :pc) ts-head-clock-pc-step)
(ts-head-clock-check (ts-head-clock-next-field :age) (ts-head-clock-reference-next :age) ts-head-clock-age-step)
(ts-head-clock-check (ts-head-clock-next-field :column) (ts-head-clock-reference-next :column) ts-head-clock-column-step)
(ts-head-clock-check (ts-head-clock-next-field :row) (ts-head-clock-reference-next :row) ts-head-clock-row-step)
(ts-head-clock-check (ts-head-clock-next-field :busy) (ts-head-clock-reference-next :busy) ts-head-clock-busy-step)
(ts-head-clock-check (ts-head-clock-next-field :fault) (ts-head-clock-reference-next :fault) ts-head-clock-fault-step)
(ts-head-clock-check (ts-sampler-store-score-form) (ts-head-clock-reference-score-strobe) ts-head-clock-score-strobe-step)

(defun ts-head-clock-next-sampler-phase-while-idle ()
  (ts-control-guarded 0 nil (ts-control-next-phase-form)))

(defun ts-head-clock-reference-sampler-phase-while-idle ()
  (ts-control-guarded 0 nil (svex-call '?* (list (ts-head-clock-terminal) 1 0))))

(ts-head-clock-check (ts-head-clock-next-sampler-phase-while-idle)
                     (ts-head-clock-reference-sampler-phase-while-idle)
                     ts-head-clock-sampler-starts-only-at-the-terminal-score)

(defun ts-head-clock-register-keys (names)
  (if (endp names) nil
    (cons (s14-public-register-key (car names)) (ts-head-clock-register-keys (cdr names)))))

(local (defthmd ts-head-clock-register-inventory
  (let* ((key (s14-public-register-key name))
         (updates (ts-head-clock-register-updates *ts-head-clock-registers*)))
    (implies (member-equal name *ts-head-clock-registers*)
             (and (not (equal key "service_rst_n"))
                  (not (equal key "uart_rx_d"))
                  (equal (svar-fix key) key)
                  (not (svex-env-boundp key (caddr (ts-machine-tables))))
                  (equal (svex-lookup key updates) (ts-row-fitted-state-form name))
                  (svex-lookup key updates))))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e member-equal) (:e consp) (:e car)
                                               (:e cdr) (:e equal) (:e ts-machine-tables)
                                               (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix)
                                               (:e ts-head-clock-register-updates) (:e svex-lookup)
                                               (:e ts-row-fitted-state-form))
                                             (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defun ts-head-clock-computed-state (env)
  (append (svex-alist-eval (ts-head-clock-register-updates *ts-head-clock-registers*) env) env))

(local (defthmd ts-head-clock-register-value-agrees-after-the-edge
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (key (s14-public-register-key name)))
    (implies (and (bitp rst) (bitp rx) (member-equal name *ts-head-clock-registers*))
             (equal (svex-env-lookup key after)
                    (svex-env-lookup key (ts-head-clock-computed-state before)))))
  :hints (("Goal"
           :use (ts-head-clock-register-inventory ts-row-state-form-denotes-actual-observed-clock)
           :in-theory
           (union-theories '(ts-head-clock-computed-state ts-row-edge-env s14-public-base-env
                             ts-row-lookup-of-binding svex-env-lookup-of-append svex-env-lookup-of-svex-alist-eval
                             svex-env-boundp-of-svex-alist-eval ts-row-state-after
                             (:e svar-p) car-cons cdr-cons mv-nth (:e mv-nth))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-clock-register-subset-agrees-after-the-edge
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (subsetp-equal names *ts-head-clock-registers*))
             (svex-envs-agree (ts-head-clock-register-keys names) after
                              (ts-head-clock-computed-state before))))
  :hints (("Goal" :induct (ts-head-clock-register-keys names)
           :in-theory (union-theories '(ts-head-clock-register-keys svex-envs-agree subsetp-equal
                                        car-cons cdr-cons ts-head-clock-register-value-agrees-after-the-edge)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors)))))

(local (defthmd ts-head-clock-field-dependencies-are-in-the-register-inventory
  (subsetp-equal (svarlist-fix (svex-vars (ts-head-clock-field field)))
                 (svarlist-fix (ts-head-clock-register-keys *ts-head-clock-registers*)))
  :hints (("Goal" :cases ((equal field :pc) (equal field :age) (equal field :column)
                          (equal field :row) (equal field :busy))
           :in-theory (union-theories '(ts-head-clock-field (:e ts-head-score-word-form)
                                        (:e ts-head-score-index-form) (:e ts-control-core-busy-form)
                                        (:e ts-head-score-contact) (:e ts-head-clock-register-keys)
                                        (:e svex-vars) (:e svarlist-fix) (:e subsetp-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-clock-next-field-is-observed-at-the-next-clock
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx))
             (equal (svex-eval (ts-head-clock-field field) after)
                    (svex-eval (ts-head-clock-next-field field) before))))
  :hints (("Goal"
           :use (ts-head-clock-field-dependencies-are-in-the-register-inventory
                 (:instance ts-head-clock-register-subset-agrees-after-the-edge (names *ts-head-clock-registers*))
                 (:instance svex-envs-agree-when-subset
                            (vars (ts-head-clock-register-keys *ts-head-clock-registers*))
                            (vars2 (svex-vars (ts-head-clock-field field)))
                            (x (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                            (y (ts-head-clock-computed-state (ts-row-edge-env rst rx prior))))
                 (:instance svex-eval-when-envs-agree
                            (x (ts-head-clock-field field))
                            (env1 (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                            (env2 (ts-head-clock-computed-state (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-head-clock-next-field ts-head-clock-computed-state
                                        svex-eval-of-svex-compose (:e subsetp-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defund ts-head-clock-model-next (field age column row)
  (case field
    (:pc 99)
    (:age (loghead 3 (1+ age)))
    (:column (if (equal age 7) (loghead 6 (1+ column)) column))
    (:row (if (and (equal age 7) (equal column 63)) (loghead 9 (1+ row)) row))
    (:busy (if (and (equal age 7) (equal column 63) (equal row 511)) 0 1))
    (otherwise 0)))

(defthmd ts-head-clock-eval-width-increment
  (implies (and (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (ts-head-clock-increment width form) env)
                  (loghead width (1+ (svex-eval form env)))))
  :hints (("Goal" :in-theory (e/d (ts-head-clock-increment s14-public-limit-term
                                  svex-eval svexlist-eval svex-apply 4vec-plus 4vec-concat
                                  4vec 4vec-p 2vec 2vec-p 2vec->val bitops::logapp-of-j-0)
                                 (loghead (tau-system)))
           :do-not-induct t)))

(defthmd ts-head-clock-eval-constant-test
  (implies (integerp n)
           (equal (svex-eval (svex-call '=== (list form n)) env)
                  (if (equal (svex-eval form env) n) -1 0)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-=== bool->vec 2vec 4vec
                                  4vec-p-when-integerp)
                                 ((tau-system))))))

(defthmd ts-head-clock-eval-boolean-and
  (implies (and (member-equal (svex-eval a env) '(0 -1))
                (member-equal (svex-eval b env) '(0 -1)))
           (equal (svex-eval (svex-call 'bitand (list a b)) env)
                  (if (and (equal (svex-eval a env) -1) (equal (svex-eval b env) -1)) -1 0)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-bitand 3vec-bitand)
                                 ((tau-system))))))

(defthmd ts-head-clock-eval-boolean-mux
  (implies (member-equal (svex-eval test env) '(0 -1))
           (equal (svex-eval (svex-call '?* (list test yes no)) env)
                  (if (equal (svex-eval test env) -1) (svex-eval yes env) (svex-eval no env))))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*)
                                 ((tau-system))))))

(local (defthmd ts-head-clock-reference-model-agree
  (let ((age (svex-eval (ts-head-clock-field :age) env))
        (column (svex-eval (ts-head-clock-field :column) env))
        (row (svex-eval (ts-head-clock-field :row) env)))
    (implies (and (integerp age) (integerp column) (integerp row))
             (and (equal (svex-eval (ts-head-clock-reference-next field) env)
                         (ts-head-clock-model-next field age column row))
                  (equal (svex-eval (ts-head-clock-reference-score-strobe) env)
                         (if (and (equal age 7) (equal column 63)) 1 0))
                  (equal (svex-eval (ts-head-clock-terminal) env)
                         (if (and (equal age 7) (equal column 63) (equal row 511)) -1 0)))))
  :hints (("Goal" :cases ((equal field :pc) (equal field :age) (equal field :column)
                          (equal field :row) (equal field :busy))
           :in-theory (union-theories '(ts-head-clock-reference-next ts-head-clock-model-next
                                        ts-head-clock-reference-score-strobe ts-head-clock-column-end
                                        ts-head-clock-row-end ts-head-clock-terminal ts-head-clock-eval-width-increment
                                        ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-and
                                        ts-head-clock-eval-boolean-mux ts-row-eval-of-integer
                                        member-equal (:e member-equal) (:e integerp) (:e natp) (:e loghead)
                                        (:e binary-+) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-clock-field-follows-reference
  (implies (and (member-equal field '(:pc :age :column :row :busy :fault)) (ts-head-clock-live-mac-p env))
           (equal (svex-eval (ts-head-clock-next-field field) env)
                  (svex-eval (ts-head-clock-reference-next field) env)))
  :hints (("Goal" :use (ts-head-clock-pc-step ts-head-clock-age-step ts-head-clock-column-step
                        ts-head-clock-row-step ts-head-clock-busy-step ts-head-clock-fault-step)
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-clock-live-mac-advances-the-physical-cursor
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (age (svex-eval (ts-head-clock-field :age) before))
         (column (svex-eval (ts-head-clock-field :column) before))
         (row (svex-eval (ts-head-clock-field :row) before)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                  (member-equal field '(:pc :age :column :row :busy :fault)))
             (and (equal (svex-eval (ts-head-clock-field field) after)
                         (ts-head-clock-model-next field age column row))
                  (equal (svex-eval (ts-sampler-store-score-form) before)
                         (if (and (equal age 7) (equal column 63)) 1 0)))))
  :hints (("Goal"
           :use (ts-head-clock-next-field-is-observed-at-the-next-clock
                 (:instance ts-head-clock-field-follows-reference (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-clock-reference-model-agree (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-clock-score-strobe-step (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p unsigned-byte-p integer-range-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-clock-terminal-mac-starts-the-fitted-sampler
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                  (ts-control-live-phase-p 0 nil before))
             (equal (svex-eval (ts-control-phase-form) after)
                    (if (and (equal (svex-eval (ts-head-clock-field :age) before) 7)
                             (equal (svex-eval (ts-head-clock-field :column) before) 63)
                             (equal (svex-eval (ts-head-clock-field :row) before) 511))
                        1 0))))
  :hints (("Goal"
           :use (ts-control-next-phase-is-observed-at-the-next-clock
                 (:instance ts-head-clock-sampler-starts-only-at-the-terminal-score (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-clock-reference-model-agree (field :pc) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-live-phase-removes-guard (phase 0) (idle nil)
                            (form (ts-control-next-phase-form)) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-live-phase-removes-guard (phase 0) (idle nil)
                            (form (svex-call '?* (list (ts-head-clock-terminal) 1 0)))
                            (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-clock-next-sampler-phase-while-idle
                                        ts-head-clock-reference-sampler-phase-while-idle ts-head-clock-eval-boolean-mux
                                        ts-row-eval-of-integer unsigned-byte-p integer-range-p
                                        member-equal (:e member-equal) (:e integerp) (:e equal)
                                        (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-clock-pack-position (age column row)
  (+ age (* 8 column) (* 512 row)))

(defun ts-head-clock-position (env)
  (ts-head-clock-pack-position (svex-eval (ts-head-clock-field :age) env)
                               (svex-eval (ts-head-clock-field :column) env)
                               (svex-eval (ts-head-clock-field :row) env)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm ts-head-clock-reference-position-counts-and-decodes-score-slots
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 6 column) (unsigned-byte-p 9 row))
           (let ((pos (ts-head-clock-pack-position age column row))
                 (age2 (ts-head-clock-model-next :age age column row))
                 (column2 (ts-head-clock-model-next :column age column row))
                 (row2 (ts-head-clock-model-next :row age column row)))
             (and (unsigned-byte-p 18 pos)
                  (equal (logtail 9 pos) row)
                  (equal (equal (loghead 9 pos) 511) (and (equal age 7) (equal column 63)))
                  (equal (ts-head-clock-model-next :busy age column row) (if (equal pos 262143) 0 1))
                  (unsigned-byte-p 3 age2) (unsigned-byte-p 6 column2) (unsigned-byte-p 9 row2)
                  (equal (ts-head-clock-pack-position age2 column2 row2) (loghead 18 (1+ pos))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-head-clock-model-next))))

(local (defthmd ts-head-clock-position-increment-does-not-wrap-before-the-last-edge
  (implies (and (unsigned-byte-p 18 pos) (< pos 262143))
           (equal (loghead 18 (1+ pos)) (1+ pos)))
  :hints (("Goal" :use ((:instance acl2::loghead-identity (size 18) (i (1+ pos))))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (loghead acl2::loghead-identity))))))

(defthmd ts-head-clock-pack-three-bits
  (equal (ts-row-pack-bits (list a b c))
         (svex-call 'concat (list 1 a (svex-call 'concat (list 1 b (svex-call 'concat (list 1 c 0)))))))
  :hints (("Goal" :in-theory (enable ts-row-pack-bits))))

(defthmd ts-head-clock-live-flags-encode-an-enabled-core
  (implies (and (equal (svex-eval (ts-head-clock-field :pc) env) 99)
                (equal (svex-eval (ts-head-clock-field :busy) env) 1)
                (equal (svex-eval (ts-head-clock-field :fault) env) 0)
                (equal (svex-eval (ts-control-cancel-form) env) 0))
           (equal (svex-eval (ts-head-clock-control-word) env) 355))
  :hints (("Goal" :in-theory (union-theories '(ts-head-clock-control-word ts-head-clock-pack-three-bits
                                               ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                               (:e 4vec-concat) (:e integerp) (:e natp) (:e equal)
                                               (:e consp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-clock-live-next-position-advances-before-terminal
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                  (< (ts-head-clock-position before) 262143)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (and (ts-head-clock-live-mac-p after)
                  (equal (ts-head-clock-position after) (1+ (ts-head-clock-position before))))))
  :hints (("Goal"
           :use ((:instance ts-head-clock-reference-position-counts-and-decodes-score-slots
                            (age (svex-eval (ts-head-clock-field :age) (ts-row-edge-env rst rx prior)))
                            (column (svex-eval (ts-head-clock-field :column) (ts-row-edge-env rst rx prior)))
                            (row (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx prior))))
                 (:instance ts-head-clock-position-increment-does-not-wrap-before-the-last-edge
                            (pos (ts-head-clock-position (ts-row-edge-env rst rx prior))))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :pc))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :age))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :column))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :row))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :busy))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :fault))
                 (:instance ts-head-clock-live-flags-encode-an-enabled-core
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-model-next
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-clock-strobe-position-is-the-last-edge-of-its-score-row
  (let ((env (ts-row-edge-env rst rx prior)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env))
             (and (equal (svex-eval (ts-sampler-store-score-form) env)
                         (if (equal (loghead 9 (ts-head-clock-position env)) 511) 1 0))
                  (equal (svex-eval (ts-head-clock-field :row) env)
                         (logtail 9 (ts-head-clock-position env))))))
  :hints (("Goal"
           :use ((:instance ts-head-clock-reference-position-counts-and-decodes-score-slots
                            (age (svex-eval (ts-head-clock-field :age) (ts-row-edge-env rst rx prior)))
                            (column (svex-eval (ts-head-clock-field :column) (ts-row-edge-env rst rx prior)))
                            (row (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx prior))))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :pc)
                            (next-rst rst) (next-rx rx)))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-clock-position (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-clock-uncanceled-window-p (history prior pos)
  (if (endp history) t
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior)))
      (and (bitp (car pins)) (bitp (cadr pins)) (< pos 262144)
           (equal (svex-eval (ts-control-cancel-form) env) 0)
           (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior pins) (1+ pos))))))

(defun ts-head-clock-observed-score-rows (history prior)
  (if (endp history) nil
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (next (ts-row-state-after prior pins)))
      (if (equal (svex-eval (ts-sampler-store-score-form) env) 1)
          (cons (svex-eval (ts-head-clock-field :row) env)
                (ts-head-clock-observed-score-rows (cdr history) next))
        (ts-head-clock-observed-score-rows (cdr history) next)))))

(defun ts-head-clock-expected-score-rows (edges pos)
  (if (zp edges) nil
    (if (equal (loghead 9 pos) 511)
        (cons (logtail 9 pos) (ts-head-clock-expected-score-rows (1- edges) (1+ pos)))
      (ts-head-clock-expected-score-rows (1- edges) (1+ pos)))))

(defthmd ts-head-clock-state-after-uses-the-two-pin-bits
  (equal (ts-row-state-after prior (list (car pins) (cadr pins)))
         (ts-row-state-after prior pins))
  :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons mv-nth)
                                             (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-clock-live-window-provides-the-next-sample
  (implies (and (consp history) (consp (cdr history)) (natp pos)
                (ts-head-clock-uncanceled-window-p history prior pos))
           (and (< pos 262143)
                (equal (svex-eval (ts-control-cancel-form)
                                  (ts-row-edge-env (caadr history) (cadadr history)
                                                   (ts-row-state-after prior (car history))))
                       0)))
  :hints (("Goal"
           :expand ((ts-head-clock-uncanceled-window-p history prior pos)
                    (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))
           :in-theory (e/d ()
                           (ts-head-clock-uncanceled-window-p ts-row-edge-env ts-row-state-after
                            ts-control-cancel-form svex-eval (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors)
           :do-not-induct t))))

(local (defthmd ts-head-clock-reference-for-a-nonempty-history
  (implies (consp history)
           (let ((later (ts-head-clock-expected-score-rows (len (cdr history)) (1+ pos))))
             (equal (ts-head-clock-expected-score-rows (len history) pos)
                    (if (equal (loghead 9 pos) 511) (cons (logtail 9 pos) later) later))))
  :hints (("Goal" :in-theory (e/d (len ts-head-clock-expected-score-rows)
                                 (loghead logtail (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-clock-observed-rows-for-a-nonempty-history
  (implies (consp history)
           (let* ((pins (car history))
                  (env (ts-row-edge-env (car pins) (cadr pins) prior))
                  (later (ts-head-clock-observed-score-rows (cdr history) (ts-row-state-after prior pins))))
             (equal (ts-head-clock-observed-score-rows history prior)
                    (if (equal (svex-eval (ts-sampler-store-score-form) env) 1)
                        (cons (svex-eval (ts-head-clock-field :row) env) later)
                      later))))
  :hints (("Goal" :in-theory (e/d (ts-head-clock-observed-score-rows)
                                 (ts-row-edge-env ts-row-state-after svex-eval (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-clock-score-rows-for-an-empty-history
  (implies (not (consp history))
           (and (equal (ts-head-clock-observed-score-rows history prior) nil)
                (equal (ts-head-clock-expected-score-rows (len history) pos) nil)))
  :hints (("Goal" :in-theory (e/d (len ts-head-clock-observed-score-rows ts-head-clock-expected-score-rows)
                                 (ts-row-edge-env ts-row-state-after svex-eval loghead logtail (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-clock-live-window-covers-its-suffix
  (implies (and (consp history) (ts-head-clock-uncanceled-window-p history prior pos))
           (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))
  :hints (("Goal" :expand ((ts-head-clock-uncanceled-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-head-clock-live-window-has-qualified-first-edge
  (implies (and (consp history) (ts-head-clock-uncanceled-window-p history prior pos))
           (and (bitp (caar history)) (bitp (cadar history))))
  :hints (("Goal" :expand ((ts-head-clock-uncanceled-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun ts-head-clock-induct-over-edges (history prior pos)
  (if (endp history) (list prior pos)
    (ts-head-clock-induct-over-edges (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))))

(defthmd ts-head-clock-score-strobes-follow-the-reference-on-every-live-prefix
  (let ((env (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (natp pos) (ts-head-clock-live-mac-p env)
                  (equal pos (ts-head-clock-position env))
                  (ts-head-clock-uncanceled-window-p history prior pos))
             (equal (ts-head-clock-observed-score-rows history prior)
                    (ts-head-clock-expected-score-rows (len history) pos))))
  :hints (("Goal" :induct (ts-head-clock-induct-over-edges history prior pos)
           :in-theory (union-theories '((:induction ts-head-clock-induct-over-edges)
                                        ts-head-clock-observed-rows-for-a-nonempty-history
                                        ts-head-clock-reference-for-a-nonempty-history ts-head-clock-score-rows-for-an-empty-history
                                        ts-head-clock-state-after-uses-the-two-pin-bits
                                        car-cons cdr-cons (:e consp) (:e equal)
                                        (:e binary-+) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-head-clock-live-window-provides-the-next-sample ts-head-clock-live-window-covers-its-suffix
                 ts-head-clock-live-window-has-qualified-first-edge
                 (:instance ts-head-clock-strobe-position-is-the-last-edge-of-its-score-row
                            (rst (caar history)) (rx (cadar history)))
                 (:instance ts-head-clock-live-next-position-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history))))
           :cases ((consp (cdr history)))
           :in-theory (union-theories '(ts-head-clock-observed-rows-for-a-nonempty-history
                                        ts-head-clock-reference-for-a-nonempty-history ts-head-clock-score-rows-for-an-empty-history
                                        ts-head-clock-state-after-uses-the-two-pin-bits natp
                                        car-cons cdr-cons (:e consp) (:e equal)
                                        (:e binary-+) (:e natp))
                                      (theory 'minimal-theory)))))

(defun ts-head-clock-row-numbers (left first)
  (if (zp left) nil
    (cons first (ts-head-clock-row-numbers (1- left) (1+ first)))))

(local (defthmd ts-head-clock-full-reference-lists-rows-zero-through-511
  (equal (ts-head-clock-expected-score-rows 262144 0) (ts-head-clock-row-numbers 512 0))
  :hints (("Goal" :in-theory (union-theories '((:e ts-head-clock-expected-score-rows)
                                               (:e ts-head-clock-row-numbers) (:e equal))
                                             (theory 'minimal-theory))))))

(defthmd ts-head-clock-all-512-physical-score-strobes-occur-in-order
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (equal (len history) 262144)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) 0)
                  (ts-head-clock-uncanceled-window-p history prior 0))
             (equal (ts-head-clock-observed-score-rows history prior) (ts-head-clock-row-numbers 512 0))))
  :hints (("Goal" :use (ts-head-clock-full-reference-lists-rows-zero-through-511
                        (:instance ts-head-clock-score-strobes-follow-the-reference-on-every-live-prefix (pos 0)))
           :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
