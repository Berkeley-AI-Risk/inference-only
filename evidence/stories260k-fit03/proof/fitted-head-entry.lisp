(in-package "SV")
(include-book "fitted-head-clock-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; PC 97 is the last saturation in the final normalization loop.
; PC 98 clears the 512 vocabulary accumulators before PC 99.
(defund ts-head-entry-eligible-p (pc env)
  (and (or (equal pc 97) (equal pc 98))
       (equal (svex-eval (ts-head-clock-control-word) env) (+ 256 pc))
       (equal (svex-eval (ts-head-clock-field :column) env) 0)
       (if (equal pc 97)
           (and (equal (svex-eval (ts-head-clock-field :age) env) 7)
                (equal (svex-eval (ts-head-clock-field :row) env) 63))
         (and (unsigned-byte-p 3 (svex-eval (ts-head-clock-field :age) env))
              (unsigned-byte-p 9 (svex-eval (ts-head-clock-field :row) env))))))

(defun ts-head-entry-guard (pc)
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-head-clock-control-word) (+ 256 pc)))
                   (svex-call 'bitand
                              (list (svex-call '=== (list (ts-head-clock-field :column) 0))
                                    (if (equal pc 97)
                                        (svex-call 'bitand
                                                   (list (svex-call '=== (list (ts-head-clock-field :age) 7))
                                                         (svex-call '=== (list (ts-head-clock-field :row) 63))))
                                      (svex-call 'bitand
                                                 (list (ts-head-clock-sized 3 (ts-head-clock-field :age))
                                                       (ts-head-clock-sized 9 (ts-head-clock-field :row))))))))))

(defun ts-head-entry-guarded (pc form)
  (svex-call '?* (list (ts-head-entry-guard pc) form 0)))

(defun ts-head-entry-clear-end ()
  (svex-call 'bitand (list (ts-head-clock-column-end)
                          (svex-call '=== (list (ts-head-clock-field :row) 511)))))

(defun ts-head-entry-next-clear-field (field)
  (case field
    (:pc (svex-call '?* (list (ts-head-entry-clear-end) 99 98)))
    (:age (ts-head-clock-increment 3 (ts-head-clock-field :age)))
    (:row (svex-call '?* (list (ts-head-clock-column-end)
                              (ts-head-clock-increment 9 (ts-head-clock-field :row))
                              (ts-head-clock-field :row))))
    (:busy 1)
    (otherwise 0)))

(defun ts-head-entry-normalizer-tail-result (field)
  (case field
    (:pc 98)
    (:busy 1)
    (otherwise 0)))

(defun ts-head-entry-logit-port-field (plane field start width)
  (let ((name (concatenate 'string "logit_" (str::natstr plane) field)))
    (svex-rewrite-top (ts-row-pack-bits (ts-head-score-word-bits name start width)))))

(defun ts-head-entry-logit-ce (plane)
  (ts-head-entry-logit-port-field plane "_ce" 0 1))

(defun ts-head-entry-logit-address (plane)
  (ts-head-entry-logit-port-field plane "_addr" 5 9))

(defun ts-head-entry-logit-data (plane)
  (ts-head-entry-logit-port-field plane "_data" 0 32))

(defun ts-head-entry-logit-clear-strobe ()
  (svex-call '?* (list (ts-head-clock-column-end) 1 0)))

(defun ts-head-entry-logit-clear-address ()
  (svex-call '?* (list (ts-head-clock-column-end) (ts-head-clock-field :row) 0)))

(defun ts-head-entry-when-writing-logit (form)
  (svex-call '?* (list (ts-head-clock-column-end) form 0)))

(defun ts-head-entry-simple-word ()
  (s14-public-limit-term 40 (svex-var (s14-public-register-key '("core" . "simple_value")))))

(defun ts-head-entry-next-simple-word ()
  (s14-public-limit-term 40 (ts-row-fitted-state-form '("core" . "simple_value"))))

(defun ts-head-entry-clear-simple-reference ()
  (svex-call '?* (list (svex-call '=== (list (ts-head-clock-field :age) 2)) 0 (ts-head-entry-simple-word))))

(defun ts-head-entry-logit-data-when-zero-is-retained (plane)
  (svex-call '?*
             (list (svex-call '=== (list (ts-head-entry-simple-word) 0))
                   (ts-head-entry-when-writing-logit (ts-head-entry-logit-data plane))
                   0)))

(local (defthmd ts-head-entry-guard-is-true-on-a-qualified-clock
  (implies (ts-head-entry-eligible-p pc env)
           (equal (svex-eval (ts-head-entry-guard pc) env) -1))
  :hints (("Goal" :cases ((equal pc 97))
           :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 3) (form (ts-head-clock-field :age)))
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 9) (form (ts-head-clock-field :row))))
           :in-theory (e/d (ts-head-entry-eligible-p ts-head-entry-guard ts-head-clock-sized
                            svex-eval svexlist-eval svex-apply 4vec-=== 4vec-bitand)
                           (ts-head-clock-field ts-head-clock-control-word s14-public-unsigned-check (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-entry-qualified-clock-selects-the-term
  (implies (ts-head-entry-eligible-p pc env)
           (equal (svex-eval (ts-head-entry-guarded pc form) env) (svex-eval form env)))
  :hints (("Goal" :use (ts-head-entry-guard-is-true-on-a-qualified-clock
                        (:instance ts-sampler-svex-true-guard-selects-the-expression (guard (ts-head-entry-guard pc))))
           :in-theory (union-theories '(ts-head-entry-guarded) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defun ts-head-entry-prove-equation (pc actual expected actual-term expected-term name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-head-entry-guarded pc actual))
       (rhs (ts-head-entry-guarded pc expected))
       (- (cw "Checking fitted head entry equation ~x0.~%" name))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(defthmd ,name
        (implies (ts-head-entry-eligible-p ,pc env)
                 (equal (svex-eval ,actual-term env) (svex-eval ,expected-term env)))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-head-entry-guarded ,pc ,actual-term))
                                  (rhs (ts-head-entry-guarded ,pc ,expected-term))
                                  (masks nil) (proof ',proof))
                        (:instance ts-head-entry-qualified-clock-selects-the-term (pc ,pc) (form ,actual-term))
                        (:instance ts-head-entry-qualified-clock-selects-the-term (pc ,pc) (form ,expected-term)))
                 :in-theory (union-theories '(,@(and (consp actual-term) (list (list :e (car actual-term))))
                                              ,@(and (consp expected-term) (list (list :e (car expected-term))))
                                              (:e ts-head-entry-logit-address) (:e ts-head-entry-logit-data)
                                              (:e ts-head-entry-guarded) (:e s14-public-bit-difference)
                                              (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                              ts-sampler-no-masks-allow-any-environment)
                                            (theory 'minimal-theory))
                 :do-not '(preprocess)
                 :do-not-induct t))))))

(defmacro ts-head-entry-check (pc actual expected name)
  `(make-event (ts-head-entry-prove-equation ,pc ,actual ,expected ',actual ',expected ',name state)))

(ts-head-entry-check 98 (ts-head-clock-next-field :pc) (ts-head-entry-next-clear-field :pc) ts-head-entry-clear-pc-step)
(ts-head-entry-check 98 (ts-head-clock-next-field :age) (ts-head-entry-next-clear-field :age) ts-head-entry-clear-age-step)
(ts-head-entry-check 98 (ts-head-clock-next-field :row) (ts-head-entry-next-clear-field :row) ts-head-entry-clear-row-step)
(ts-head-entry-check 98 (ts-head-clock-next-field :column) 0 ts-head-entry-clear-column-step)
(ts-head-entry-check 98 (ts-head-clock-next-field :busy) 1 ts-head-entry-clear-busy-step)
(ts-head-entry-check 98 (ts-head-clock-next-field :fault) 0 ts-head-entry-clear-fault-step)
(ts-head-entry-check 98 (ts-sampler-store-score-form) 0 ts-head-entry-clear-never-strobes-a-score)

(ts-head-entry-check 97 (ts-head-clock-next-field :pc) (ts-head-entry-normalizer-tail-result :pc) ts-head-entry-normalizer-pc-step)
(ts-head-entry-check 97 (ts-head-clock-next-field :age) 0 ts-head-entry-normalizer-age-step)
(ts-head-entry-check 97 (ts-head-clock-next-field :row) 0 ts-head-entry-normalizer-row-step)
(ts-head-entry-check 97 (ts-head-clock-next-field :column) 0 ts-head-entry-normalizer-column-step)
(ts-head-entry-check 97 (ts-head-clock-next-field :busy) 1 ts-head-entry-normalizer-busy-step)
(ts-head-entry-check 97 (ts-head-clock-next-field :fault) 0 ts-head-entry-normalizer-fault-step)

(ts-head-entry-check 98 (ts-head-entry-next-simple-word) (ts-head-entry-clear-simple-reference) ts-head-entry-clear-simple-step)
(ts-head-entry-check 98 (ts-head-entry-logit-ce 0) (ts-head-entry-logit-clear-strobe) ts-head-entry-low-logit-clear-strobe)
(ts-head-entry-check 98 (ts-head-entry-logit-ce 1) (ts-head-entry-logit-clear-strobe) ts-head-entry-high-logit-clear-strobe)
(ts-head-entry-check 98 (ts-head-entry-when-writing-logit (ts-head-entry-logit-address 0))
                     (ts-head-entry-logit-clear-address) ts-head-entry-low-logit-clear-address)
(ts-head-entry-check 98 (ts-head-entry-when-writing-logit (ts-head-entry-logit-address 1))
                     (ts-head-entry-logit-clear-address) ts-head-entry-high-logit-clear-address)
(ts-head-entry-check 98 (ts-head-entry-logit-data-when-zero-is-retained 0) 0 ts-head-entry-low-logit-clear-data)
(ts-head-entry-check 98 (ts-head-entry-logit-data-when-zero-is-retained 1) 0 ts-head-entry-high-logit-clear-data)

(defun ts-head-entry-next-reference (pc field)
  (if (equal pc 97) (ts-head-entry-normalizer-tail-result field) (ts-head-entry-next-clear-field field)))

(defund ts-head-entry-cursor-next (pc field age row)
  (case field
    (:pc (if (equal pc 97) 98 (if (and (equal age 7) (equal row 511)) 99 98)))
    (:age (if (equal pc 97) 0 (loghead 3 (1+ age))))
    (:row (cond ((equal pc 97) 0)
                ((equal age 7) (loghead 9 (1+ row)))
                (t row)))
    (:busy 1)
    (otherwise 0)))

(local (defthmd ts-head-entry-reference-and-numerical-cursor-agree
  (let ((age (svex-eval (ts-head-clock-field :age) env))
        (row (svex-eval (ts-head-clock-field :row) env)))
    (implies (and (integerp age) (integerp row))
             (equal (svex-eval (ts-head-entry-next-reference pc field) env)
                    (ts-head-entry-cursor-next pc field age row))))
  :hints (("Goal" :cases ((equal pc 97) (equal field :pc) (equal field :age) (equal field :row) (equal field :busy))
           :in-theory (union-theories '(ts-head-entry-next-reference ts-head-entry-cursor-next
                                        ts-head-entry-normalizer-tail-result ts-head-entry-next-clear-field
                                        ts-head-entry-clear-end ts-head-clock-column-end ts-head-clock-eval-width-increment
                                        ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-and
                                        ts-head-clock-eval-boolean-mux ts-row-eval-of-integer
                                        member-equal (:e member-equal) (:e integerp) (:e natp)
                                        (:e binary-+) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-entry-next-field-follows-reference
  (implies (and (ts-head-entry-eligible-p pc env) (member-equal field '(:pc :row :age :column :busy :fault)))
           (equal (svex-eval (ts-head-clock-next-field field) env)
                  (svex-eval (ts-head-entry-next-reference pc field) env)))
  :hints (("Goal" :cases ((equal pc 97))
           :use (ts-head-entry-clear-pc-step ts-head-entry-clear-age-step ts-head-entry-clear-row-step
                 ts-head-entry-clear-column-step ts-head-entry-clear-busy-step ts-head-entry-clear-fault-step
                 ts-head-entry-normalizer-pc-step ts-head-entry-normalizer-age-step ts-head-entry-normalizer-row-step
                 ts-head-entry-normalizer-column-step ts-head-entry-normalizer-busy-step
                 ts-head-entry-normalizer-fault-step)
           :in-theory (union-theories '(ts-head-entry-eligible-p ts-head-entry-next-reference
                                        (:e ts-head-entry-normalizer-tail-result) (:e ts-head-entry-next-clear-field)
                                        member-equal (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-entry-qualified-clock-advances-the-physical-cursor
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (age (svex-eval (ts-head-clock-field :age) before))
         (row (svex-eval (ts-head-clock-field :row) before)))
    (implies (and (bitp rst) (bitp rx) (ts-head-entry-eligible-p pc before)
                  (member-equal field '(:pc :row :age :column :busy :fault)))
             (equal (svex-eval (ts-head-clock-field field) after)
                    (ts-head-entry-cursor-next pc field age row))))
  :hints (("Goal" :use (ts-head-clock-next-field-is-observed-at-the-next-clock
                        (:instance ts-head-entry-next-field-follows-reference (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-entry-reference-and-numerical-cursor-agree (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-entry-eligible-p unsigned-byte-p integer-range-p (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-entry-simple-key-is-not-an-input-parameter
  (not (svex-env-boundp (s14-public-register-key '("core" . "simple_value")) (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(local (defthmd ts-head-entry-simple-is-observed-at-the-next-clock
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-head-entry-simple-word)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-head-entry-next-simple-word) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-head-entry-simple-key-is-not-an-input-parameter
                        (:instance ts-row-state-form-denotes-actual-observed-clock (name '("core" . "simple_value"))))
           :in-theory (union-theories '(ts-head-entry-simple-word ts-head-entry-next-simple-word s14-public-limit-term
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp)
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append (:e s14-public-register-key)
                                        ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth)
                                        (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-entry-clear-issues-zero-and-holds-it-to-the-write
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-entry-eligible-p 98 before))
             (equal (svex-eval (ts-head-entry-simple-word) after)
                    (if (equal (svex-eval (ts-head-clock-field :age) before) 2)
                        0 (svex-eval (ts-head-entry-simple-word) before)))))
  :hints (("Goal" :use (ts-head-entry-simple-is-observed-at-the-next-clock
                        (:instance ts-head-entry-clear-simple-step (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-entry-clear-simple-reference ts-head-clock-eval-constant-test
                                        ts-head-clock-eval-boolean-mux ts-row-eval-of-integer
                                        member-equal (:e member-equal) (:e integerp) (:e equal)
                                        (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-entry-eval-logit-clear-guard
  (let ((active (equal (svex-eval (ts-head-clock-field :age) env) 7)))
    (and (equal (svex-eval (ts-head-entry-logit-clear-strobe) env) (if active 1 0))
         (equal (svex-eval (ts-head-entry-logit-clear-address) env)
                (if active (svex-eval (ts-head-clock-field :row) env) 0))
         (equal (svex-eval (ts-head-entry-when-writing-logit form) env)
                (if active (svex-eval form env) 0))))
  :hints (("Goal" :in-theory (union-theories '(ts-head-entry-logit-clear-strobe ts-head-entry-logit-clear-address
                                               ts-head-entry-when-writing-logit ts-head-clock-column-end
                                               ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                               ts-row-eval-of-integer member-equal (:e member-equal)
                                               (:e integerp) (:e equal) (:e consp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-entry-eval-logit-data-when-zero-is-retained
  (implies (equal (svex-eval (ts-head-entry-simple-word) env) 0)
           (equal (svex-eval (ts-head-entry-logit-data-when-zero-is-retained plane) env)
                  (svex-eval (ts-head-entry-when-writing-logit (ts-head-entry-logit-data plane)) env)))
  :hints (("Goal" :in-theory (union-theories '(ts-head-entry-logit-data-when-zero-is-retained
                                               ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                               member-equal (:e member-equal) (:e integerp)
                                               (:e equal) (:e consp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd ts-head-entry-clear-stores-zero-in-both-physical-logit-banks
  (let ((write (equal (svex-eval (ts-head-clock-field :age) env) 7)))
    (implies (and (ts-head-entry-eligible-p 98 env) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-head-entry-logit-ce plane) env) (if write 1 0))
                  (implies write
                           (and (equal (svex-eval (ts-head-entry-logit-address plane) env)
                                       (svex-eval (ts-head-clock-field :row) env))
                                (implies (equal (svex-eval (ts-head-entry-simple-word) env) 0)
                                         (equal (svex-eval (ts-head-entry-logit-data plane) env) 0)))))))
  :hints (("Goal" :cases ((equal plane 0) (equal (svex-eval (ts-head-clock-field :age) env) 7))
           :use (ts-head-entry-low-logit-clear-strobe ts-head-entry-high-logit-clear-strobe
                 ts-head-entry-low-logit-clear-address ts-head-entry-high-logit-clear-address
                 ts-head-entry-low-logit-clear-data ts-head-entry-high-logit-clear-data)
           :in-theory (union-theories '(ts-head-entry-eval-logit-clear-guard
                                        ts-head-entry-eval-logit-data-when-zero-is-retained
                                        ts-row-eval-of-integer member-equal (:e integerp)
                                        (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-entry-clear-position (env)
  (+ (svex-eval (ts-head-clock-field :age) env) (* 8 (svex-eval (ts-head-clock-field :row) env))))

(defund ts-head-entry-clear-at-position-p (env pos)
  (and (ts-head-entry-eligible-p 98 env)
       (equal (ts-head-entry-clear-position env) pos)
       (implies (<= 3 (svex-eval (ts-head-clock-field :age) env))
                (equal (svex-eval (ts-head-entry-simple-word) env) 0))))

(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm ts-head-entry-clear-position-advances-and-decodes-the-write
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row))
           (let* ((pos (+ age (* 8 row)))
                  (age2 (ts-head-entry-cursor-next 98 :age age row))
                  (row2 (ts-head-entry-cursor-next 98 :row age row)))
             (and (unsigned-byte-p 12 pos)
                  (equal (logtail 3 pos) row)
                  (equal (equal (loghead 3 pos) 7) (equal age 7))
                  (equal (+ age2 (* 8 row2)) (loghead 12 (1+ pos)))
                  (equal (ts-head-entry-cursor-next 98 :pc age row) (if (equal pos 4095) 99 98))
                  (unsigned-byte-p 3 age2) (unsigned-byte-p 9 row2)
                  (implies (equal pos 4095) (and (equal age 7) (equal row 511) (equal age2 0) (equal row2 0)))
                  (implies (and (<= 3 age2) (not (equal age 2))) (<= 3 age)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-head-entry-cursor-next))))

(local (defthmd ts-head-entry-eligible-clear-flags-are-physical
  (implies (and (equal (svex-eval (ts-head-clock-field :pc) env) 98)
                (equal (svex-eval (ts-head-clock-field :busy) env) 1)
                (equal (svex-eval (ts-head-clock-field :fault) env) 0)
                (equal (svex-eval (ts-control-cancel-form) env) 0))
           (equal (svex-eval (ts-head-clock-control-word) env) 354))
  :hints (("Goal" :in-theory (union-theories '(ts-head-clock-control-word ts-head-clock-pack-three-bits
                                               ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                               (:e 4vec-concat) (:e integerp) (:e natp) (:e equal))
                                             (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-head-entry-final-normalizer-store-enters-the-clear-pass
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-entry-eligible-p 97 before)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (ts-head-entry-clear-at-position-p after 0)))
  :hints (("Goal"
           :use ((:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 97) (field :pc))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 97) (field :age))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 97) (field :row))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 97) (field :column))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 97) (field :busy))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 97) (field :fault))
                 (:instance ts-head-entry-eligible-clear-flags-are-physical
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-head-entry-eligible-p ts-head-entry-cursor-next
                                        ts-head-entry-clear-at-position-p ts-head-entry-clear-position
                                        (:e unsigned-byte-p) (:e member-equal) (:e equal) (:e binary-+) (:e binary-*)
                                        (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-entry-clear-counter-does-not-wrap-before-the-last-edge
  (implies (and (unsigned-byte-p 12 pos) (< pos 4095))
           (equal (loghead 12 (1+ pos)) (1+ pos)))
  :hints (("Goal" :use ((:instance acl2::loghead-identity (size 12) (i (1+ pos))))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (loghead acl2::loghead-identity))))))

(defthmd ts-head-entry-live-clear-advances-before-terminal
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-entry-clear-at-position-p before pos)
                  (< pos 4095) (equal (svex-eval (ts-control-cancel-form) after) 0))
             (ts-head-entry-clear-at-position-p after (1+ pos))))
  :hints (("Goal"
           :use ((:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :pc))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :age))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :row))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :column))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :busy))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :fault))
                 (:instance ts-head-entry-clear-position-advances-and-decodes-the-write
                            (age (svex-eval (ts-head-clock-field :age) (ts-row-edge-env rst rx prior)))
                            (row (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx prior))))
                 (:instance ts-head-entry-eligible-clear-flags-are-physical
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
                 ts-head-entry-clear-counter-does-not-wrap-before-the-last-edge
                 ts-head-entry-clear-issues-zero-and-holds-it-to-the-write)
           :in-theory (union-theories '(ts-head-entry-clear-at-position-p ts-head-entry-clear-position
                                        ts-head-entry-eligible-p ts-head-entry-cursor-next
                                        (:e member-equal) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-head-entry-terminal-clear-enters-the-fitted-mac-scan
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-entry-clear-at-position-p before 4095)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (and (ts-head-clock-live-mac-p after)
                  (equal (ts-head-clock-position after) 0))))
  :hints (("Goal"
           :use ((:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :pc))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :age))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :row))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :column))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :busy))
                 (:instance ts-head-entry-qualified-clock-advances-the-physical-cursor (pc 98) (field :fault))
                 (:instance ts-head-entry-clear-position-advances-and-decodes-the-write
                            (age (svex-eval (ts-head-clock-field :age) (ts-row-edge-env rst rx prior)))
                            (row (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx prior))))
                 (:instance ts-head-clock-live-flags-encode-an-enabled-core
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-head-entry-clear-at-position-p ts-head-entry-clear-position
                                        ts-head-entry-eligible-p ts-head-entry-cursor-next
                                        ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-pack-position
                                        (:e member-equal) (:e equal) (:e binary-+) (:e binary-*) (:e loghead)
                                        (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-entry-expected-logit-write (row)
  (list 1 1 row row 0 0))

(defun ts-head-entry-logit-write (env)
  (let ((low (svex-eval (ts-head-entry-logit-ce 0) env))
        (high (svex-eval (ts-head-entry-logit-ce 1) env)))
    (if (and (equal low 0) (equal high 0)) nil
      (list low high
            (svex-eval (ts-head-entry-logit-address 0) env)
            (svex-eval (ts-head-entry-logit-address 1) env)
            (svex-eval (ts-head-entry-logit-data 0) env)
            (svex-eval (ts-head-entry-logit-data 1) env)))))

(defthmd ts-head-entry-logit-clear-observation-is-exact
  (implies (ts-head-entry-clear-at-position-p env pos)
           (and (unsigned-byte-p 12 pos)
                (equal (ts-head-entry-logit-write env)
                       (if (equal (loghead 3 pos) 7)
                           (ts-head-entry-expected-logit-write (logtail 3 pos))
                         nil))))
  :hints (("Goal"
           :use ((:instance ts-head-entry-clear-position-advances-and-decodes-the-write
                            (age (svex-eval (ts-head-clock-field :age) env))
                            (row (svex-eval (ts-head-clock-field :row) env)))
                 (:instance ts-head-entry-clear-stores-zero-in-both-physical-logit-banks (plane 0))
                 (:instance ts-head-entry-clear-stores-zero-in-both-physical-logit-banks (plane 1)))
           :in-theory (union-theories '(ts-head-entry-clear-at-position-p ts-head-entry-clear-position
                                        ts-head-entry-eligible-p ts-head-entry-logit-write ts-head-entry-expected-logit-write
                                        (:e member-equal) (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-entry-live-clear-window-p (history prior pos)
  (if (endp history) t
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior)))
      (and (bitp (car pins)) (bitp (cadr pins)) (< pos 4096)
           (equal (svex-eval (ts-control-cancel-form) env) 0)
           (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior pins) (1+ pos))))))

(defun ts-head-entry-observed-logit-writes (history prior)
  (if (endp history) nil
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (next (ts-row-state-after prior pins))
           (event (ts-head-entry-logit-write env)))
      (if event (cons event (ts-head-entry-observed-logit-writes (cdr history) next))
        (ts-head-entry-observed-logit-writes (cdr history) next)))))

(defun ts-head-entry-expected-logit-writes (edges pos)
  (if (zp edges) nil
    (if (equal (loghead 3 pos) 7)
        (cons (ts-head-entry-expected-logit-write (logtail 3 pos))
              (ts-head-entry-expected-logit-writes (1- edges) (1+ pos)))
      (ts-head-entry-expected-logit-writes (1- edges) (1+ pos)))))

(local (defthmd ts-head-entry-window-head-and-tail
  (implies (and (consp history) (ts-head-entry-live-clear-window-p history prior pos))
           (and (bitp (caar history)) (bitp (cadar history)) (< pos 4096)
                (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))
  :hints (("Goal" :expand ((ts-head-entry-live-clear-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-head-entry-clear-window-provides-the-next-sample
  (implies (and (consp history) (consp (cdr history)) (natp pos)
                (ts-head-entry-live-clear-window-p history prior pos))
           (and (< pos 4095)
                (equal (svex-eval (ts-control-cancel-form)
                                  (ts-row-edge-env (caadr history) (cadadr history)
                                                   (ts-row-state-after prior (car history))))
                       0)))
  :hints (("Goal" :expand ((ts-head-entry-live-clear-window-p history prior pos)
                           (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior (car history))
                                                              (1+ pos)))
           :in-theory (e/d ()
                           (ts-head-entry-live-clear-window-p ts-row-edge-env ts-row-state-after
                            ts-control-cancel-form svex-eval (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors)
           :do-not-induct t))))

(local (defthmd ts-head-entry-reference-logit-writes-for-a-nonempty-history
  (implies (consp history)
           (let ((later (ts-head-entry-expected-logit-writes (len (cdr history)) (1+ pos))))
             (equal (ts-head-entry-expected-logit-writes (len history) pos)
                    (if (equal (loghead 3 pos) 7)
                        (cons (ts-head-entry-expected-logit-write (logtail 3 pos)) later) later))))
  :hints (("Goal" :in-theory (e/d (len ts-head-entry-expected-logit-writes)
                                 (ts-head-entry-expected-logit-write loghead logtail (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-entry-observed-logit-writes-for-a-nonempty-history
  (implies (consp history)
           (let* ((pins (car history))
                  (env (ts-row-edge-env (car pins) (cadr pins) prior))
                  (event (ts-head-entry-logit-write env))
                  (later (ts-head-entry-observed-logit-writes (cdr history) (ts-row-state-after prior pins))))
             (equal (ts-head-entry-observed-logit-writes history prior)
                    (if event (cons event later) later))))
  :hints (("Goal" :expand ((ts-head-entry-observed-logit-writes history prior))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-head-entry-logit-writes-for-an-empty-history
  (implies (not (consp history))
           (and (equal (ts-head-entry-observed-logit-writes history prior) nil)
                (equal (ts-head-entry-expected-logit-writes (len history) pos) nil)))
  :hints (("Goal" :in-theory (e/d (len ts-head-entry-observed-logit-writes ts-head-entry-expected-logit-writes)
                                 (ts-row-edge-env ts-row-state-after ts-head-entry-logit-write loghead logtail (tau-system)))
           :do-not-induct t))))

(local (defun ts-head-entry-induct-over-clear-edges (history prior pos)
  (if (endp history) (list prior pos)
    (ts-head-entry-induct-over-clear-edges (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))))

(defthmd ts-head-entry-logit-clears-follow-the-reference-on-every-live-prefix
  (let ((env (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (natp pos) (ts-head-entry-clear-at-position-p env pos)
                  (ts-head-entry-live-clear-window-p history prior pos))
             (equal (ts-head-entry-observed-logit-writes history prior)
                    (ts-head-entry-expected-logit-writes (len history) pos))))
  :hints (("Goal" :induct (ts-head-entry-induct-over-clear-edges history prior pos)
           :in-theory (union-theories '((:induction ts-head-entry-induct-over-clear-edges)
                                        ts-head-entry-logit-writes-for-an-empty-history
                                        ts-head-entry-observed-logit-writes-for-a-nonempty-history
                                        ts-head-entry-reference-logit-writes-for-a-nonempty-history
                                        ts-head-clock-state-after-uses-the-two-pin-bits
                                        car-cons cdr-cons (:e consp) (:e equal) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-head-entry-window-head-and-tail ts-head-entry-clear-window-provides-the-next-sample
                 (:instance ts-head-entry-logit-clear-observation-is-exact
                            (env (ts-row-edge-env (caar history) (cadar history) prior)))
                 (:instance ts-head-entry-live-clear-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history))))
           :cases ((consp (cdr history)))
           :in-theory (union-theories '(ts-head-entry-logit-writes-for-an-empty-history
                                        ts-head-entry-observed-logit-writes-for-a-nonempty-history
                                        ts-head-entry-reference-logit-writes-for-a-nonempty-history
                                        ts-head-entry-expected-logit-write ts-head-clock-state-after-uses-the-two-pin-bits natp
                                        car-cons cdr-cons (:e consp) (:e equal) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory)))))

(defun ts-head-entry-logit-rows-with-zero-payload (left index)
  (if (zp left) nil
    (cons (ts-head-entry-expected-logit-write index)
          (ts-head-entry-logit-rows-with-zero-payload (1- left) (1+ index)))))

(local (defthmd ts-head-entry-full-reference-writes-512-zero-logits-in-order
  (equal (ts-head-entry-expected-logit-writes 4096 0)
         (ts-head-entry-logit-rows-with-zero-payload 512 0))
  :hints (("Goal" :in-theory (union-theories '((:e ts-head-entry-expected-logit-writes)
                                               (:e ts-head-entry-logit-rows-with-zero-payload) (:e equal))
                                             (theory 'minimal-theory))))))

(defthmd ts-head-entry-full-clear-pass-issues-all-512-physical-zero-writes
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (equal (len history) 4096)
                  (ts-head-entry-clear-at-position-p first 0)
                  (ts-head-entry-live-clear-window-p history prior 0))
             (equal (ts-head-entry-observed-logit-writes history prior)
                    (ts-head-entry-logit-rows-with-zero-payload 512 0))))
  :hints (("Goal" :use (ts-head-entry-full-reference-writes-512-zero-logits-in-order
                        (:instance ts-head-entry-logit-clears-follow-the-reference-on-every-live-prefix (pos 0)))
           :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthm ts-head-entry-replay-first-edge
  (equal (ts-row-replay history prior)
         (if (consp history)
             (ts-row-replay (cdr history) (ts-row-state-after prior (car history)))
           prior))
  :rule-classes nil
  :hints (("Goal" :expand ((ts-row-replay history prior))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthm ts-head-entry-clear-window-end-position
  (implies (equal (+ pos (len history)) 4096)
           (and (implies (not (consp history)) (equal pos 4096))
                (implies (and (consp history) (not (consp (cdr history))))
                         (equal pos 4095))
                (implies (consp history)
                         (equal (+ (1+ pos) (len (cdr history))) 4096))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable len)
           :do-not-induct t))))

(defthmd ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
    (implies (and (natp pos) (equal (+ pos (len history)) 4096)
                  (ts-head-entry-clear-at-position-p first pos)
                  (ts-head-entry-live-clear-window-p history prior pos)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (and (ts-head-clock-live-mac-p after)
                  (equal (ts-head-clock-position after) 0))))
  :hints (("Goal" :induct (ts-head-entry-induct-over-clear-edges history prior pos)
           :in-theory (union-theories '((:induction ts-head-entry-induct-over-clear-edges)
                                        ts-head-clock-state-after-uses-the-two-pin-bits
                                        car-cons cdr-cons (:e consp) (:e equal) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr history)))
           :use (ts-head-entry-clear-window-end-position ts-head-entry-window-head-and-tail
                 ts-head-entry-clear-window-provides-the-next-sample
                 ts-head-entry-replay-first-edge
                 (:instance ts-head-entry-replay-first-edge
                            (history (cdr history))
                            (prior (ts-row-state-after prior (car history))))
                 (:instance ts-head-entry-live-clear-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history)))
                 (:instance ts-head-entry-terminal-clear-enters-the-fitted-mac-scan
                            (rst (caar history)) (rx (cadar history))))
           :in-theory (union-theories '(ts-head-clock-state-after-uses-the-two-pin-bits
                                        natp car-cons cdr-cons
                                        (:e consp) (:e equal) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :use (ts-head-entry-clear-window-end-position
                 (:instance ts-head-entry-logit-clear-observation-is-exact
                            (env (ts-row-edge-env (caar history) (cadar history) prior))))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd ts-head-entry-nonempty-window-starts-without-cancellation
  (implies (and (consp history) (ts-head-entry-live-clear-window-p history prior pos))
           (equal (svex-eval (ts-control-cancel-form)
                             (ts-row-edge-env (caar history) (cadar history) prior))
                  0))
  :hints (("Goal" :expand ((ts-head-entry-live-clear-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-head-entry-zero-plus-history-length
  (equal (+ 0 (len history)) (len history))))

(defthmd ts-head-entry-final-normalizer-starts-the-ordered-logit-and-score-passes
  (let* ((normalizer (ts-row-edge-env rst rx prior))
         (clear-prior (ts-row-state-after prior (list rst rx)))
         (mac-prior (ts-row-replay clear-history clear-prior))
         (mac (ts-row-edge-env (caar mac-history) (cadar mac-history) mac-prior)))
    (implies (and (bitp rst) (bitp rx) (ts-head-entry-eligible-p 97 normalizer)
                  (consp clear-history) (equal (len clear-history) 4096)
                  (ts-head-entry-live-clear-window-p clear-history clear-prior 0)
                  (equal (len mac-history) 262144)
                  (equal (svex-eval (ts-control-cancel-form) mac) 0)
                  (ts-head-clock-uncanceled-window-p mac-history mac-prior 0))
             (and (equal (ts-head-entry-observed-logit-writes clear-history clear-prior)
                         (ts-head-entry-logit-rows-with-zero-payload 512 0))
                  (equal (ts-head-clock-observed-score-rows mac-history mac-prior)
                         (ts-head-clock-row-numbers 512 0)))))
  :hints (("Goal"
           :use ((:instance ts-head-entry-final-normalizer-store-enters-the-clear-pass
                            (next-rst (caar clear-history)) (next-rx (cadar clear-history)))
                 (:instance ts-head-entry-nonempty-window-starts-without-cancellation
                            (history clear-history) (prior (ts-row-state-after prior (list rst rx))) (pos 0))
                 (:instance ts-head-entry-full-clear-pass-issues-all-512-physical-zero-writes
                            (history clear-history) (prior (ts-row-state-after prior (list rst rx))))
                 (:instance ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
                            (history clear-history) (prior (ts-row-state-after prior (list rst rx))) (pos 0)
                            (next-rst (caar mac-history)) (next-rx (cadar mac-history)))
                 (:instance ts-head-clock-all-512-physical-score-strobes-occur-in-order
                            (history mac-history)
                            (prior (ts-row-replay clear-history (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-head-entry-zero-plus-history-length (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
