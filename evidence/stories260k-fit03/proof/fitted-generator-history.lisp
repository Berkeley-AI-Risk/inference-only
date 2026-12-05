(in-package "SV")
(include-book "fitted-cdf-reference-token"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The SV expressions for the four controls and the xoroshiro word update.

(defun ts-rng-gate-fields ()
  (list (ts-row-pre-contact-term "reset_n") (ts-control-cancel-form)
        (ts-row-pre-contact-term "seed_write") (ts-cdf-commit-form)))

(defun ts-rng-gate-pattern (pattern fields)
  (if (endp pattern) -1
    (let ((tail (ts-rng-gate-pattern (cdr pattern) (cdr fields))))
      (if (equal (car pattern) :any) tail
        (svex-call 'bitand
                   (list (svex-call '=== (list (car fields) (svex-quote (car pattern)))) tail))))))

(defun ts-rng-on-pattern (pattern form)
  (svex-call '?* (list (ts-rng-gate-pattern pattern (ts-rng-gate-fields)) form 0)))

(defun ts-rng-rotate (amount form)
  (let ((split (- 64 amount)))
    (svex-call 'concat (list amount (svex-call 'partsel (list split amount form))
                                   (svex-call 'partsel (list 0 split form))))))

(defun ts-rng-advanced-form (name)
  (let* ((lo (ts-draw-state-low)) (mix (svex-call 'bitxor (list (ts-draw-state-high) lo))))
    (if (equal name "state_hi") (ts-rng-rotate 28 mix)
      (s14-public-limit-term 64
        (svex-call 'bitxor (list (ts-rng-rotate 49 lo)
                                 (svex-call 'bitxor (list mix (svex-call 'concat (list 21 0 mix))))))))))

; Check the reset, hold, rewind, settings and commit branches against the actual fitted registers.

(defun ts-rng-pending-word () (s14-public-limit-term 128 (svex-var (s14-public-register-key "pending_seed"))))

(defun ts-rng-loaded-form (name)
  (let ((seed (ts-rng-pending-word)))
    (if (member-equal name '("seed_hi" "state_hi"))
        (svex-call 'partsel (list 64 64 seed))
      (svex-call '?* (list (svex-call '=== (list seed 0)) 1 (s14-public-limit-term 64 seed))))))

(defun ts-rng-branch-data (kind name)
  (case kind
    (:clear (list (ts-draw-register-form (if (equal name "state_lo") "seed_lo" "seed_hi"))))
    (:set (list (ts-rng-pending-word)))
    (:commit (list (ts-draw-state-low) (ts-draw-state-high)))
    (otherwise nil)))

(defun ts-rng-branch-sizes (kind)
  (case kind (:clear '(64)) (:set '(128)) (:commit '(64 64)) (otherwise nil)))

(defun ts-rng-branch-pattern (kind)
  (case kind (:reset '(0 :any :any :any)) (:clear '(1 1 0 0)) (:set '(1 0 1 0))
        (:commit '(1 0 0 1)) (:keep-seed '(1 :any 0 :any)) (otherwise '(1 0 0 0))))

(defun ts-rng-reference-form (kind name)
  (case kind (:reset (if (member-equal name '("seed_lo" "state_lo")) 1 0))
        (:clear (car (ts-rng-branch-data kind name))) (:set (ts-rng-loaded-form name))
        (:commit (ts-rng-advanced-form name)) (otherwise (ts-draw-register-form name))))

(defun ts-rng-qualified-form (kind name form)
  (ts-rng-on-pattern (ts-rng-branch-pattern kind)
    (ts-product-clock-guarded (ts-rng-branch-sizes kind) (ts-rng-branch-data kind name) form)))

(defun ts-rng-branch-contact-proof (kind name theorem state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((left (ts-rng-qualified-form kind name (ts-draw-next-register-form name)))
       (right (ts-rng-qualified-form kind name (ts-rng-reference-form kind name)))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference left right) nil)))
    (value `(defthmd ,theorem
              (equal (svex-eval (ts-rng-qualified-form ,kind ,name (ts-draw-next-register-form ,name)) env)
                     (svex-eval (ts-rng-qualified-form ,kind ,name (ts-rng-reference-form ,kind ,name)) env))
              :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                               (lhs (ts-rng-qualified-form ,kind ,name (ts-draw-next-register-form ,name)))
                                               (rhs (ts-rng-qualified-form ,kind ,name (ts-rng-reference-form ,kind ,name)))
                                               (masks nil) (proof ',proof)))
                        :in-theory (union-theories '((:e ts-rng-qualified-form) (:e ts-draw-next-register-form)
                                                     (:e ts-rng-reference-form) (:e s14-public-bit-difference)
                                                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                                     (:e integerp) ts-sampler-no-masks-allow-any-environment)
                                                   (theory 'minimal-theory))
                        :do-not '(preprocess) :do-not-induct t))))))

(defmacro ts-rng-check-branch (kind name theorem)
  `(make-event (ts-rng-branch-contact-proof ,kind ,name ',theorem state)))

(ts-rng-check-branch :reset "seed_lo" ts-rng-fitted-reset-seed-lo)
(ts-rng-check-branch :reset "seed_hi" ts-rng-fitted-reset-seed-hi)
(ts-rng-check-branch :reset "state_lo" ts-rng-fitted-reset-state-lo)
(ts-rng-check-branch :reset "state_hi" ts-rng-fitted-reset-state-hi)
(ts-rng-check-branch :set "seed_lo" ts-rng-fitted-set-seed-lo)
(ts-rng-check-branch :set "seed_hi" ts-rng-fitted-set-seed-hi)
(ts-rng-check-branch :set "state_lo" ts-rng-fitted-set-state-lo)
(ts-rng-check-branch :set "state_hi" ts-rng-fitted-set-state-hi)
(ts-rng-check-branch :keep-seed "seed_lo" ts-rng-fitted-keep-seed-seed-lo)
(ts-rng-check-branch :keep-seed "seed_hi" ts-rng-fitted-keep-seed-seed-hi)
(ts-rng-check-branch :clear "state_lo" ts-rng-fitted-clear-state-lo)
(ts-rng-check-branch :clear "state_hi" ts-rng-fitted-clear-state-hi)
(ts-rng-check-branch :commit "state_lo" ts-rng-fitted-commit-state-lo)
(ts-rng-check-branch :commit "state_hi" ts-rng-fitted-commit-state-hi)
(ts-rng-check-branch :hold "state_lo" ts-rng-fitted-hold-state-lo)
(ts-rng-check-branch :hold "state_hi" ts-rng-fitted-hold-state-hi)

; Remove the proof guards on the defined bits and observe the physical register outputs.

(defund ts-rng-pattern-matches-p (pattern fields env)
  (if (endp pattern) t
    (and (or (equal (car pattern) :any)
             (and (bitp (car pattern)) (equal (svex-eval (car fields) env) (car pattern))))
         (ts-rng-pattern-matches-p (cdr pattern) (cdr fields) env))))

(defthmd ts-rng-matching-controls-enable-the-gate
  (implies (ts-rng-pattern-matches-p pattern fields env)
           (equal (svex-eval (ts-rng-gate-pattern pattern fields) env) -1))
  :hints (("Goal" :induct (ts-rng-gate-pattern pattern fields)
           :in-theory (union-theories '((:induction ts-rng-gate-pattern) ts-rng-pattern-matches-p
                                        ts-rng-gate-pattern ts-head-clock-eval-constant-test
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer
                                        bitp endp car-cons cdr-cons
                                        (:e svex-quote) (:e 4vec-fix) (:e equal) (:e integerp) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))))

(defthmd ts-rng-qualified-form-selects-its-term
  (implies (and (ts-rng-pattern-matches-p (ts-rng-branch-pattern kind) (ts-rng-gate-fields) env)
                (ts-product-clock-defined-operands-p (ts-rng-branch-sizes kind) (ts-rng-branch-data kind name) env))
           (equal (svex-eval (ts-rng-qualified-form kind name form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-rng-gate-pattern (ts-rng-branch-pattern kind) (ts-rng-gate-fields)))
                                   (form (ts-product-clock-guarded (ts-rng-branch-sizes kind) (ts-rng-branch-data kind name) form))))
           :in-theory (union-theories '(ts-rng-qualified-form ts-rng-on-pattern ts-rng-matching-controls-enable-the-gate
                                        ts-product-clock-defined-operands-select-the-term)
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-seed-registers-are-not-static-inputs
  (implies (member-equal name '("seed_lo" "seed_hi"))
           (not (svex-env-boundp (s14-public-register-key (cons "sampler" name))
                                 (caddr (ts-machine-tables)))))
  :hints (("Goal" :cases ((equal name "seed_lo") (equal name "draw_bits"))
           :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                        member-equal car-cons cdr-cons
                                        (:e car) (:e cdr) (:e svex-env-boundp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-seed-register-form-observed-at-the-next-edge
  (implies (and (bitp rst) (bitp rx) (member-equal name '("seed_lo" "seed_hi")))
           (equal (svex-eval (ts-draw-register-form name)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-draw-next-register-form name) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :cases ((equal name "seed_lo") (equal name "draw_bits"))
           :use (ts-rng-seed-registers-are-not-static-inputs
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name (cons "sampler" name))))
           :in-theory (union-theories '(ts-draw-register-form ts-draw-next-register-form s14-public-limit-term
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp)
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons
                                        (:e cons) (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))

                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Interpret the fitted mask, shifts, rotation and XOR using integer arithmetic.

(defthmd ts-rng-concat-on-integers
  (implies (and (natp width) (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (svex-call 'concat (list width a b)) env)
                  (logapp width (svex-eval a env) (svex-eval b env))))
  :hints (("Goal" :use ((:instance ts-row-eval-constant-width-concat (low a) (high b)))
           :in-theory (union-theories '(4vec-concat 4vec 4vec-p 4vec->upper 4vec->lower 2vec 2vec-p 2vec->val
                                        natp ifix acl2::lifix (:type-prescription logapp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd ts-rng-xor-on-integers
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (svex-call 'bitxor (list a b)) env)
                  (logxor (svex-eval a env) (svex-eval b env))))
  :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply 4vec-bitxor
                                        4veclist-fix 4veclist-nth-safe-of-cons 2vec 2vec-p 2vec->val
                                        4vec 4vec-p 4vec->upper 4vec->lower 4vec-fix ifix car-cons cdr-cons
                                        bitops::logxor-of-self (:e binary-logior) (:e lognot) binary-logior binary-logand zip lognot
                                        acl2::lifix (:e zp) (:e car) (:e cdr) (:e fnsym-fix) (:e consp) (:e equal) (:type-prescription binary-logxor))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defun ts-rng-numeric-rotate (amount x)
  (let ((split (- 64 amount)))
    (logapp amount (loghead amount (logtail split x)) (loghead split x))))

(defthmd ts-rng-rotate-on-an-integer
  (implies (and (natp amount) (<= amount 64) (integerp (svex-eval form env)))
           (equal (svex-eval (ts-rng-rotate amount form) env) (ts-rng-numeric-rotate amount (svex-eval form env))))
  :hints (("Goal" :in-theory (union-theories '(ts-rng-rotate ts-rng-numeric-rotate ts-rng-concat-on-integers
                                        ts-draw-known-slice-is-loghead-of-logtail bitops::logtail-of-0-i
                                        (:type-prescription acl2::loghead-type) ifix natp (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defthmd ts-rng-width-on-an-integer
  (implies (and (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
  :hints (("Goal" :in-theory (union-theories '(s14-public-limit-term ts-rng-concat-on-integers
                                        ts-row-eval-of-integer bitops::logapp-of-j-0 (:e integerp) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(fgl::def-fgl-thm ts-rng-shifts-and-xors-compute-both-reference-words
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
           (let* ((mix (logxor hi lo)) (next (acl2::ts-advance (list lo hi))))
             (and (equal (loghead 64 (logxor (ts-rng-numeric-rotate 49 lo) (logxor mix (logapp 21 0 mix)))) (car next))
                  (equal (ts-rng-numeric-rotate 28 mix) (cadr next)))))
  :rule-classes nil :hints (("Goal" :in-theory (enable ts-rng-numeric-rotate acl2::ts-advance acl2::ts-rotl acl2::ts-u64))))

(defthmd ts-rng-advanced-form-is-the-reference-generator
  (let ((lo (svex-eval (ts-draw-state-low) env)) (hi (svex-eval (ts-draw-state-high) env)))
    (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
             (equal (svex-eval (ts-rng-advanced-form name) env)
                    (if (equal name "state_hi") (cadr (acl2::ts-advance (list lo hi))) (car (acl2::ts-advance (list lo hi)))))))
  :hints (("Goal" :use ((:instance ts-rng-shifts-and-xors-compute-both-reference-words
                                   (lo (svex-eval (ts-draw-state-low) env)) (hi (svex-eval (ts-draw-state-high) env))))
           :in-theory (union-theories '(ts-rng-advanced-form ts-rng-numeric-rotate ts-rng-xor-on-integers ts-rng-concat-on-integers
                                        ts-rng-width-on-an-integer ts-rng-rotate-on-an-integer
                                        ts-row-eval-of-integer (:type-prescription ts-rng-numeric-rotate)
                                        (:type-prescription binary-logxor) (:type-prescription acl2::loghead-type)
                                        (:type-prescription logapp) unsigned-byte-p integer-range-p natp
                                        (:e unary--) (:e binary-+) (:e natp) (:e <) (:e expt) (:e integerp) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

; The settings value and each xoroshiro update produce two defined 64-bit words.

(fgl::def-fgl-thm ts-rng-seed-slices-implement-reference-initialization
  (implies (unsigned-byte-p 128 seed)
           (and (equal (if (equal seed 0) 1 (loghead 64 seed)) (car (acl2::ts-initial seed)))
                (equal (loghead 64 (logtail 64 seed)) (cadr (acl2::ts-initial seed)))))
  :rule-classes nil :hints (("Goal" :in-theory (enable acl2::ts-initial acl2::ts-u64))))

(defthmd ts-rng-loaded-form-is-the-reference-seed
  (let ((seed (svex-eval (ts-rng-pending-word) env)))
    (implies (unsigned-byte-p 128 seed)
             (equal (svex-eval (ts-rng-loaded-form name) env)
                    (if (member-equal name '("seed_hi" "state_hi"))
                        (cadr (acl2::ts-initial seed)) (car (acl2::ts-initial seed))))))
  :hints (("Goal" :use ((:instance ts-rng-seed-slices-implement-reference-initialization (seed (svex-eval (ts-rng-pending-word) env))))
           :in-theory (union-theories '(ts-rng-loaded-form ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                        ts-draw-known-slice-is-loghead-of-logtail ts-rng-width-on-an-integer
                                        ts-row-eval-of-integer unsigned-byte-p integer-range-p (:e integerp)
                                        (:e expt) (:e natp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defund ts-rng-words-p (words)
  (and (unsigned-byte-p 64 (car words)) (unsigned-byte-p 64 (cadr words))
       (equal words (list (car words) (cadr words)))))

(fgl::def-fgl-thm ts-rng-initialization-yields-two-words
  (implies (unsigned-byte-p 128 seed) (ts-rng-words-p (acl2::ts-initial seed)))
  :rule-classes nil :hints (("Goal" :in-theory (enable ts-rng-words-p acl2::ts-initial acl2::ts-u64))))

(fgl::def-fgl-thm ts-rng-advance-yields-two-words
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
           (ts-rng-words-p (acl2::ts-advance (list lo hi))))
  :rule-classes nil :hints (("Goal" :in-theory (enable ts-rng-words-p acl2::ts-advance acl2::ts-rotl acl2::ts-u64))))

; Lift the individual physical branch certificates to a single register rule.

(defund ts-rng-branch-supported-p (kind name)
  (if (member-equal name '("state_lo" "state_hi"))
      (member-eq kind '(:reset :set :hold :clear :commit))
    (and (member-equal name '("seed_lo" "seed_hi")) (member-eq kind '(:reset :set :keep-seed)))))

(defthmd ts-rng-each-supported-contact-has-its-fitted-certificate
  (implies (ts-rng-branch-supported-p kind name)
           (equal (svex-eval (ts-rng-qualified-form kind name (ts-draw-next-register-form name)) env)
                  (svex-eval (ts-rng-qualified-form kind name (ts-rng-reference-form kind name)) env)))
  :hints (("Goal" :in-theory (union-theories '(ts-rng-branch-supported-p member-equal car-cons cdr-cons (:e consp) (:e equal)
                         ts-rng-fitted-reset-seed-lo
                         ts-rng-fitted-reset-seed-hi
                         ts-rng-fitted-reset-state-lo
                         ts-rng-fitted-reset-state-hi
                         ts-rng-fitted-set-seed-lo
                         ts-rng-fitted-set-seed-hi
                         ts-rng-fitted-set-state-lo
                         ts-rng-fitted-set-state-hi
                         ts-rng-fitted-keep-seed-seed-lo
                         ts-rng-fitted-keep-seed-seed-hi
                         ts-rng-fitted-clear-state-lo
                         ts-rng-fitted-clear-state-hi
                         ts-rng-fitted-commit-state-lo
                         ts-rng-fitted-commit-state-hi
                         ts-rng-fitted-hold-state-lo
                         ts-rng-fitted-hold-state-hi)
                         (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-gates-compute-the-authorized-register-value
  (implies (and (ts-rng-branch-supported-p kind name)
                (ts-rng-pattern-matches-p (ts-rng-branch-pattern kind) (ts-rng-gate-fields) env)
                (ts-product-clock-defined-operands-p (ts-rng-branch-sizes kind) (ts-rng-branch-data kind name) env))
           (equal (svex-eval (ts-draw-next-register-form name) env)
                  (svex-eval (ts-rng-reference-form kind name) env)))
  :hints (("Goal" :use ts-rng-each-supported-contact-has-its-fitted-certificate
           :in-theory (union-theories '(ts-rng-qualified-form-selects-its-term) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-each-word-is-observed-after-the-real-edge
  (implies (and (bitp rst) (bitp rx) (member-equal name '("seed_lo" "seed_hi" "state_lo" "state_hi")))
           (equal (svex-eval (ts-draw-register-form name)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-draw-next-register-form name) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-rng-seed-register-form-observed-at-the-next-edge ts-draw-register-form-observed-at-the-next-edge)
           :in-theory (union-theories '(member-equal car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Decode a seed action from the fitted controls. Its payload is read only on accepted settings.

(defun ts-rng-kind (env)
  (cond ((ts-rng-pattern-matches-p (ts-rng-branch-pattern :reset) (ts-rng-gate-fields) env) :reset)
        ((ts-rng-pattern-matches-p (ts-rng-branch-pattern :clear) (ts-rng-gate-fields) env) :clear)
        ((ts-rng-pattern-matches-p (ts-rng-branch-pattern :set) (ts-rng-gate-fields) env) :set)
        ((ts-rng-pattern-matches-p (ts-rng-branch-pattern :commit) (ts-rng-gate-fields) env) :commit)
        ((ts-rng-pattern-matches-p (ts-rng-branch-pattern :hold) (ts-rng-gate-fields) env) :hold)
        (t :unknown)))

(defun ts-rng-observed-action (env)
  (let ((kind (ts-rng-kind env)))
    (if (eq kind :set) (list kind (svex-eval (ts-rng-pending-word) env)) (list kind))))

(defun ts-rng-defined-action-p (action)
  (or (member-eq (car action) '(:reset :hold :clear :commit))
      (and (eq (car action) :set) (unsigned-byte-p 128 (cadr action)))))

(defun ts-rng-configured-words (env)
  (list (svex-eval (ts-draw-register-form "seed_lo") env) (svex-eval (ts-draw-register-form "seed_hi") env)))

(defun ts-rng-current-words (env)
  (list (svex-eval (ts-draw-state-low) env) (svex-eval (ts-draw-state-high) env)))

(defun ts-rng-configuration-after (action seed)
  (case (car action) (:reset '(1 0)) (:set (acl2::ts-initial (cadr action))) (otherwise seed)))

(defun ts-rng-generator-after (action seed words)
  (case (car action) (:reset '(1 0)) (:clear seed) (:set (acl2::ts-initial (cadr action)))
        (:commit (acl2::ts-advance words)) (otherwise words)))

(defthmd ts-rng-defined-actions-preserve-word-widths
  (implies (and (ts-rng-defined-action-p action) (ts-rng-words-p seed) (ts-rng-words-p words))
           (and (ts-rng-words-p (ts-rng-configuration-after action seed))
                (ts-rng-words-p (ts-rng-generator-after action seed words))))
  :hints (("Goal" :cases ((equal (car action) :commit) (equal (car action) :set) (equal (car action) :reset))
           :use ((:instance ts-rng-initialization-yields-two-words (seed (cadr action)))
                 (:instance ts-rng-advance-yields-two-words (lo (car words)) (hi (cadr words))))
           :in-theory (union-theories '(ts-rng-defined-action-p ts-rng-configuration-after ts-rng-generator-after
                                        ts-rng-words-p unsigned-byte-p integer-range-p car-cons cdr-cons
                                        member-equal (:e consp) (:e integerp) (:e expt) (:e <) (:e equal)
                                        (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-ordinary-actions-also-hold-the-configuration
  (implies (and (member-eq kind '(:clear :commit :hold))
                (ts-rng-pattern-matches-p (ts-rng-branch-pattern kind) (ts-rng-gate-fields) env))
           (ts-rng-pattern-matches-p (ts-rng-branch-pattern :keep-seed) (ts-rng-gate-fields) env))
  :hints (("Goal" :in-theory (union-theories '(ts-rng-pattern-matches-p ts-rng-gate-fields
                                        ts-rng-branch-pattern member-equal car-cons cdr-cons
                                        (:e equal) (:e consp) (:e car) (:e cdr) (:e bitp) (:e endp))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Derive the configured and live word pairs for each possible action.

(defun ts-rng-next-configuration (env)
  (list (svex-eval (ts-draw-next-register-form "seed_lo") env) (svex-eval (ts-draw-next-register-form "seed_hi") env)))

(defun ts-rng-next-generator (env)
  (list (svex-eval (ts-draw-next-register-form "state_lo") env) (svex-eval (ts-draw-next-register-form "state_hi") env)))

(defthmd ts-rng-reset-edge-computes-both-pairs
  (let ((seed (ts-rng-configured-words env)) (words (ts-rng-current-words env))
        (action '(:reset)))
    (implies (and (ts-rng-pattern-matches-p (ts-rng-branch-pattern :reset) (ts-rng-gate-fields) env))
             (and (equal (ts-rng-next-configuration env) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-next-generator env) (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :use ((:instance ts-rng-gates-compute-the-authorized-register-value (kind :reset) (name "seed_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :reset) (name "seed_hi"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :reset) (name "state_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :reset) (name "state_hi")))
           :in-theory (union-theories '(ts-rng-next-configuration ts-rng-next-generator ts-rng-configured-words
                                        ts-rng-current-words ts-rng-configuration-after ts-rng-generator-after
                                        ts-rng-reference-form ts-rng-branch-supported-p ts-rng-branch-sizes
                                        ts-rng-branch-data ts-product-clock-defined-operands-p
                                        ts-rng-advanced-form-is-the-reference-generator ts-rng-loaded-form-is-the-reference-seed
                                        ts-draw-state-low ts-draw-state-high ts-rng-words-p ts-row-eval-of-integer
                                        car-cons cdr-cons endp (:e natp) (:e consp) (:e integerp) (:e equal)
                                        (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-hold-edge-computes-both-pairs
  (let ((seed (ts-rng-configured-words env)) (words (ts-rng-current-words env))
        (action '(:hold)))
    (implies (and (ts-rng-pattern-matches-p (ts-rng-branch-pattern :hold) (ts-rng-gate-fields) env))
             (and (equal (ts-rng-next-configuration env) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-next-generator env) (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :use ((:instance ts-rng-gates-compute-the-authorized-register-value (kind :keep-seed) (name "seed_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :keep-seed) (name "seed_hi"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :hold) (name "state_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :hold) (name "state_hi"))
                         (:instance ts-rng-ordinary-actions-also-hold-the-configuration (kind :hold)))
           :in-theory (union-theories '(ts-rng-next-configuration ts-rng-next-generator ts-rng-configured-words
                                        ts-rng-current-words ts-rng-configuration-after ts-rng-generator-after
                                        ts-rng-reference-form ts-rng-branch-supported-p ts-rng-branch-sizes
                                        ts-rng-branch-data ts-product-clock-defined-operands-p
                                        ts-rng-advanced-form-is-the-reference-generator ts-rng-loaded-form-is-the-reference-seed
                                        ts-draw-state-low ts-draw-state-high ts-rng-words-p ts-row-eval-of-integer
                                        car-cons cdr-cons endp (:e natp) (:e consp) (:e integerp) (:e equal)
                                        (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-set-edge-computes-both-pairs
  (let ((seed (ts-rng-configured-words env)) (words (ts-rng-current-words env))
        (action (list :set (svex-eval (ts-rng-pending-word) env))))
    (implies (and (ts-rng-pattern-matches-p (ts-rng-branch-pattern :set) (ts-rng-gate-fields) env)
                  (unsigned-byte-p 128 (svex-eval (ts-rng-pending-word) env)))
             (and (equal (ts-rng-next-configuration env) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-next-generator env) (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :use ((:instance ts-rng-initialization-yields-two-words (seed (svex-eval (ts-rng-pending-word) env)))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :set) (name "seed_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :set) (name "seed_hi"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :set) (name "state_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :set) (name "state_hi")))
           :in-theory (union-theories '(ts-rng-next-configuration ts-rng-next-generator ts-rng-configured-words
                                        ts-rng-current-words ts-rng-configuration-after ts-rng-generator-after
                                        ts-rng-reference-form ts-rng-branch-supported-p ts-rng-branch-sizes
                                        ts-rng-branch-data ts-product-clock-defined-operands-p
                                        ts-rng-advanced-form-is-the-reference-generator ts-rng-loaded-form-is-the-reference-seed
                                        ts-draw-state-low ts-draw-state-high ts-rng-words-p ts-row-eval-of-integer
                                        car-cons cdr-cons endp (:e natp) (:e consp) (:e integerp) (:e equal)
                                        (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-clear-edge-computes-both-pairs
  (let ((seed (ts-rng-configured-words env)) (words (ts-rng-current-words env))
        (action '(:clear)))
    (implies (and (ts-rng-pattern-matches-p (ts-rng-branch-pattern :clear) (ts-rng-gate-fields) env)
                  (ts-rng-words-p seed))
             (and (equal (ts-rng-next-configuration env) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-next-generator env) (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :use ((:instance ts-rng-gates-compute-the-authorized-register-value (kind :keep-seed) (name "seed_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :keep-seed) (name "seed_hi"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :clear) (name "state_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :clear) (name "state_hi"))
                         (:instance ts-rng-ordinary-actions-also-hold-the-configuration (kind :clear)))
           :in-theory (union-theories '(ts-rng-next-configuration ts-rng-next-generator ts-rng-configured-words
                                        ts-rng-current-words ts-rng-configuration-after ts-rng-generator-after
                                        ts-rng-reference-form ts-rng-branch-supported-p ts-rng-branch-sizes
                                        ts-rng-branch-data ts-product-clock-defined-operands-p
                                        ts-rng-advanced-form-is-the-reference-generator ts-rng-loaded-form-is-the-reference-seed
                                        ts-draw-state-low ts-draw-state-high ts-rng-words-p ts-row-eval-of-integer
                                        car-cons cdr-cons endp (:e natp) (:e consp) (:e integerp) (:e equal)
                                        (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-commit-edge-computes-both-pairs
  (let ((seed (ts-rng-configured-words env)) (words (ts-rng-current-words env))
        (action '(:commit)))
    (implies (and (ts-rng-pattern-matches-p (ts-rng-branch-pattern :commit) (ts-rng-gate-fields) env)
                  (ts-rng-words-p words))
             (and (equal (ts-rng-next-configuration env) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-next-generator env) (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :use ((:instance ts-rng-gates-compute-the-authorized-register-value (kind :keep-seed) (name "seed_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :keep-seed) (name "seed_hi"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :commit) (name "state_lo"))
                         (:instance ts-rng-gates-compute-the-authorized-register-value (kind :commit) (name "state_hi"))
                         (:instance ts-rng-advance-yields-two-words (lo (svex-eval (ts-draw-state-low) env)) (hi (svex-eval (ts-draw-state-high) env)))
                         (:instance ts-rng-ordinary-actions-also-hold-the-configuration (kind :commit)))
           :in-theory (union-theories '(ts-rng-next-configuration ts-rng-next-generator ts-rng-configured-words
                                        ts-rng-current-words ts-rng-configuration-after ts-rng-generator-after
                                        ts-rng-reference-form ts-rng-branch-supported-p ts-rng-branch-sizes
                                        ts-rng-branch-data ts-product-clock-defined-operands-p
                                        ts-rng-advanced-form-is-the-reference-generator ts-rng-loaded-form-is-the-reference-seed
                                        ts-draw-state-low ts-draw-state-high ts-rng-words-p ts-row-eval-of-integer
                                        car-cons cdr-cons endp (:e natp) (:e consp) (:e integerp) (:e equal)
                                        (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Apply the action rule to a real edge and establish the starting state from reset.

(defthmd ts-rng-circuit-register-pairs-follow-the-observed-action
  (let ((action (ts-rng-observed-action env))
        (seed (ts-rng-configured-words env)) (words (ts-rng-current-words env)))
    (implies (and (ts-rng-defined-action-p action)
                  (or (eq (car action) :reset) (and (ts-rng-words-p seed) (ts-rng-words-p words))))
             (and (equal (ts-rng-next-configuration env) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-next-generator env) (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :use (ts-rng-reset-edge-computes-both-pairs ts-rng-clear-edge-computes-both-pairs
                         ts-rng-set-edge-computes-both-pairs ts-rng-commit-edge-computes-both-pairs
                         ts-rng-hold-edge-computes-both-pairs)
           :in-theory (union-theories '(ts-rng-kind ts-rng-observed-action ts-rng-defined-action-p
                                        car-cons cdr-cons (:e car) (:e cdr) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-post-clock-words-are-the-four-physical-next-values
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx))
             (and (equal (ts-rng-configured-words after) (ts-rng-next-configuration before))
                  (equal (ts-rng-current-words after) (ts-rng-next-generator before)))))
  :hints (("Goal" :use ((:instance ts-rng-each-word-is-observed-after-the-real-edge (name "seed_lo"))
                         (:instance ts-rng-each-word-is-observed-after-the-real-edge (name "seed_hi"))
                         (:instance ts-rng-each-word-is-observed-after-the-real-edge (name "state_lo"))
                         (:instance ts-rng-each-word-is-observed-after-the-real-edge (name "state_hi")))
           :in-theory (union-theories '(ts-rng-configured-words ts-rng-current-words ts-rng-next-configuration
                                        ts-rng-next-generator ts-draw-state-low ts-draw-state-high (:e member-equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-reset-contact-is-the-qualified-service-pin
  (implies (bitp rst) (equal (svex-eval (ts-row-pre-contact-term "reset_n") (ts-row-edge-env rst rx prior)) rst))
  :hints (("Goal" :use ((:instance ts-row-eval-constant-width-concat (width 1) (low (svex-var "service_rst_n")) (high 0)
                                   (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-probability-variable-is-its-environment-binding (key "service_rst_n") (env (ts-row-edge-env rst rx prior)))
                         (:instance svex-rewrite-top-correct
                                   (x (ts-row-pre-contact-term "reset_n")) (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '((:e ts-row-pre-contact-term) (:e svex-rewrite-top)
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env
                                        ts-row-lookup-of-binding bitp (:e svar-p) (:e svar-fix) (:e svex-var)
                                        (:e svex-call) (:e integerp) (:e natp) (:e 4vec-fix) (:e 4vec-concat) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-asserted-service-reset-establishes-all-four-words
  (let ((after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list 0 rx)))))
    (implies (bitp rx) (and (equal (ts-rng-configured-words after) '(1 0))
                            (equal (ts-rng-current-words after) '(1 0)))))
  :hints (("Goal" :use ((:instance ts-rng-post-clock-words-are-the-four-physical-next-values (rst 0))
                         (:instance ts-rng-reset-edge-computes-both-pairs (env (ts-row-edge-env 0 rx prior)))
                         (:instance ts-rng-reset-contact-is-the-qualified-service-pin (rst 0)))
           :in-theory (union-theories '(ts-rng-configuration-after ts-rng-generator-after ts-rng-pattern-matches-p
                                        ts-rng-gate-fields ts-rng-branch-pattern car-cons cdr-cons endp
                                        (:e bitp) (:e equal) (:e car) (:e cdr) (:e consp))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Induct over the pin history and compare against a separate replay of its seed actions.

(defun ts-rng-first-env (pins prior next-rst next-rx)
  (if (consp pins) (ts-row-edge-env (caar pins) (cadar pins) prior)
    (ts-row-edge-env next-rst next-rx prior)))

(defun ts-rng-pin-actions (pins prior)
  (if (endp pins) nil
    (cons (ts-rng-observed-action (ts-row-edge-env (caar pins) (cadar pins) prior))
          (ts-rng-pin-actions (cdr pins) (ts-row-state-after prior (car pins))))))

(defun ts-rng-qualified-actions-p (pins prior)
  (if (endp pins) t
    (and (bitp (caar pins)) (bitp (cadar pins))
         (ts-rng-defined-action-p (ts-rng-observed-action (ts-row-edge-env (caar pins) (cadar pins) prior)))
         (ts-rng-qualified-actions-p (cdr pins) (ts-row-state-after prior (car pins))))))

(defun ts-rng-replay-actions (actions seed words)
  (if (endp actions) (list seed words)
    (ts-rng-replay-actions (cdr actions) (ts-rng-configuration-after (car actions) seed)
                           (ts-rng-generator-after (car actions) seed words))))

(defun ts-rng-pin-induction (pins prior seed words)
  (if (endp pins) (list prior seed words)
    (let ((action (ts-rng-observed-action (ts-row-edge-env (caar pins) (cadar pins) prior))))
      (ts-rng-pin-induction (cdr pins) (ts-row-state-after prior (car pins))
                            (ts-rng-configuration-after action seed) (ts-rng-generator-after action seed words)))))

(defthmd ts-rng-first-physical-action-supplies-the-next-replay-state
  (let* ((before (ts-row-edge-env (caar pins) (cadar pins) prior))
         (action (ts-rng-observed-action before))
         (after (ts-rng-first-env (cdr pins) (ts-row-state-after prior (car pins)) next-rst next-rx)))
    (implies (and (consp pins) (ts-rng-qualified-actions-p pins prior)
                  (equal (ts-rng-configured-words before) seed) (equal (ts-rng-current-words before) words)
                  (ts-rng-words-p seed) (ts-rng-words-p words))
             (and (equal (ts-rng-configured-words after) (ts-rng-configuration-after action seed))
                  (equal (ts-rng-current-words after) (ts-rng-generator-after action seed words))
                  (ts-rng-words-p (ts-rng-configuration-after action seed))
                  (ts-rng-words-p (ts-rng-generator-after action seed words)))))
  :hints (("Goal" :cases ((consp (cdr pins)))
           :use ((:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
                 (:instance ts-rng-circuit-register-pairs-follow-the-observed-action
                            (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
                 (:instance ts-rng-defined-actions-preserve-word-widths
                            (action (ts-rng-observed-action (ts-row-edge-env (caar pins) (cadar pins) prior))))
                 (:instance ts-rng-post-clock-words-are-the-four-physical-next-values
                            (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-rng-post-clock-words-are-the-four-physical-next-values
                            (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins))))
           :expand ((ts-rng-qualified-actions-p pins prior))
           :in-theory (union-theories '(ts-rng-first-env endp) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rng-finite-pin-history-replays-the-fitted-seed-actions
  (let ((first (ts-rng-first-env pins prior next-rst next-rx))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay pins prior))))
    (implies (and (ts-rng-qualified-actions-p pins prior) (ts-rng-words-p seed) (ts-rng-words-p words)
                  (equal (ts-rng-configured-words first) seed) (equal (ts-rng-current-words first) words))
             (equal (list (ts-rng-configured-words after) (ts-rng-current-words after))
                    (ts-rng-replay-actions (ts-rng-pin-actions pins prior) seed words))))
  :hints (("Goal" :induct (ts-rng-pin-induction pins prior seed words)
           :in-theory (union-theories '((:induction ts-rng-pin-induction) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ts-rng-first-physical-action-supplies-the-next-replay-state
           :expand ((ts-rng-qualified-actions-p pins prior) (ts-row-replay pins prior) (ts-rng-pin-actions pins prior)
                    (:free (a d) (ts-rng-replay-actions (cons a d) seed words)))
           :in-theory (union-theories '(endp ts-rng-first-env (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-row-replay pins prior) (ts-rng-pin-actions pins prior))
           :in-theory (union-theories '(ts-rng-first-env ts-rng-replay-actions endp (:e endp)) (theory 'minimal-theory)))))

(defthmd ts-rng-reset-history-replays-from-the-default-seed
  (let* ((start (ts-row-state-after powerup (list 0 rx)))
         (after (ts-row-edge-env next-rst next-rx (ts-row-replay pins start))))
    (implies (and (bitp rx) (ts-rng-qualified-actions-p pins start))
             (equal (list (ts-rng-configured-words after) (ts-rng-current-words after))
                    (ts-rng-replay-actions (ts-rng-pin-actions pins start) '(1 0) '(1 0)))))
  :hints (("Goal" :cases ((consp pins))
           :use ((:instance ts-rng-asserted-service-reset-establishes-all-four-words (prior powerup))
                 (:instance ts-rng-asserted-service-reset-establishes-all-four-words (prior powerup)
                            (next-rst (caar pins)) (next-rx (cadar pins)))
                 (:instance ts-rng-finite-pin-history-replays-the-fitted-seed-actions
                            (prior (ts-row-state-after powerup (list 0 rx))) (seed '(1 0)) (words '(1 0))))
           :in-theory (union-theories '(ts-rng-first-env (:e ts-rng-words-p) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the reset history whose endpoint is the draw in the numerical head and mass scan.

(defun ts-rng-defined-action-list-p (actions)
  (if (endp actions) t
    (and (ts-rng-defined-action-p (car actions)) (ts-rng-defined-action-list-p (cdr actions)))))

(defthmd ts-rng-qualified-pins-supply-defined-actions
  (implies (ts-rng-qualified-actions-p pins prior) (ts-rng-defined-action-list-p (ts-rng-pin-actions pins prior)))
  :hints (("Goal" :induct (ts-rng-pin-actions pins prior)
           :in-theory (union-theories '(ts-rng-pin-actions ts-rng-qualified-actions-p ts-rng-defined-action-list-p
                                        car-cons cdr-cons endp (:e consp) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-rng-replay-delivers-defined-seed-and-generator-words
  (let ((end (ts-rng-replay-actions actions seed words)))
    (implies (and (ts-rng-defined-action-list-p actions) (ts-rng-words-p seed) (ts-rng-words-p words))
             (and (ts-rng-words-p (car end)) (ts-rng-words-p (cadr end)))))
  :hints (("Goal" :induct (ts-rng-replay-actions actions seed words)
           :in-theory (union-theories '(ts-rng-replay-actions ts-rng-defined-action-list-p endp
                                        ts-rng-defined-actions-preserve-word-widths car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(defun ts-rng-observed-history-to-draw (before-frame clears head-pins mass-pins)
  (append before-frame clears (take 262144 head-pins) (take 2048 mass-pins)))

(defthmd ts-rng-observed-history-reaches-the-exact-draw
  (let ((frame (ts-row-replay before-frame start)))
    (implies (and (<= 262144 (len head-pins)) (<= 2048 (len mass-pins)))
             (equal (ts-row-replay (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins) start)
                    (ts-cdf-draw-entry clears head-pins frame mass-pins))))
  :hints (("Goal" :in-theory (union-theories '(ts-rng-observed-history-to-draw ts-head-logit-replay-of-appended-history
                                        ts-cdf-draw-entry ts-head-logit-slot-state-replays-the-taken-prefix (:e natp))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defun ts-rng-from-default (pins start)
  (cadr (ts-rng-replay-actions (ts-rng-pin-actions pins start) '(1 0) '(1 0))))

(defthmd ts-rng-the-draw-words-come-from-the-earlier-reset-and-action-history
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (frame (ts-row-replay before-frame start))
         (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
         (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
    (implies (and (bitp first-rx) (<= 262144 (len head-pins)) (<= 2048 (len mass-pins))
                  (ts-rng-qualified-actions-p pins start))
             (and (equal words (ts-rng-from-default pins start)) (ts-rng-words-p words))))
  :hints (("Goal" :use ((:instance ts-rng-reset-history-replays-from-the-default-seed
                                   (rx first-rx) (next-rst rst) (next-rx rx)
                                   (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)))
                        (:instance ts-rng-observed-history-reaches-the-exact-draw
                                   (start (ts-row-state-after powerup (list 0 first-rx))))
                        (:instance ts-rng-replay-delivers-defined-seed-and-generator-words
                                   (seed '(1 0)) (words '(1 0))
                                   (actions (ts-rng-pin-actions (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)
                                                                (ts-row-state-after powerup (list 0 first-rx))))))
           :in-theory (union-theories '(ts-rng-from-default ts-rng-qualified-pins-supply-defined-actions
                                        ts-cdf-generator-words ts-rng-current-words car-cons cdr-cons (:e ts-rng-words-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Use the history-derived generator state in the physical token theorem.

(defthmd ts-rng-qualified-head-has-all-dot-product-clocks
  (implies (ts-head-maximum-qualified-scan-p clears head-pins frame)
           (<= 262144 (len head-pins)))
  :hints (("Goal" :in-theory (union-theories '(ts-head-maximum-qualified-scan-p) (theory 'minimal-theory)))))

(defthmd ts-rng-fitted-tape-token-uses-the-replayed-seed-history
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (frame (ts-row-replay before-frame start))
         (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
         (head-start (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins head-start))
         (mass-start (ts-head-arithmetic-slot-state 262144 head-pins head-start))
         (draw-start (ts-cdf-draw-entry clears head-pins frame mass-pins))
         (draw (ts-row-edge-env rst rx draw-start))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after draw-start (list rst rx))))
         (product (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx))
         (selection (ts-row-replay product-pins product))
         (cross (ts-head-arithmetic-slot-env 1023 cdf-pins selection))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (bitp first-rx) (ts-rng-qualified-actions-p pins start)
                  (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins)) (ts-head-clock-uncanceled-window-p mass-pins mass-start 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins product 0)
                  (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins selection 0))
             (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
                  (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
                  (equal (svex-eval (ts-cdf-tape-payload) cross)
                         (car (acl2::ts-sample scores table (ts-rng-from-default pins start)))))))
  :hints (("Goal" :use (ts-rng-the-draw-words-come-from-the-earlier-reset-and-action-history
                         (:instance ts-rng-qualified-head-has-all-dot-product-clocks
                                    (frame (ts-row-replay before-frame (ts-row-state-after powerup (list 0 first-rx)))))
                         (:instance ts-cdf-last-cross-commits-the-executable-sampled-token-to-tape
                                    (frame (ts-row-replay before-frame (ts-row-state-after powerup (list 0 first-rx))))))
           :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-generator-words ts-cdf-selection-entry
                                        ts-rng-words-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
