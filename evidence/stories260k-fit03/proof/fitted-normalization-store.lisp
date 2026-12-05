; Trace the final saturated activation from its scalar input through the fitted 16-bit RAM write.
(in-package "SV")
(include-book "fitted-exponential-history"
  :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-norm-a (name next) (ts-launch-word 64 (cons "core" name) next))
(defun ts-norm-lane (next) (ts-launch-word 16 '("core" . "simple_value") next))
(defun ts-norm-clamped (word)
 (let ((signed (svex-call 'signx (list 64 word))))
    (ts-slow-select (m5d-vg-test '< signed -32768) 32768
     (ts-slow-select (m5d-vg-test '< 32767 signed) 32767 (s14-public-limit-term 16 word)))))
(defun ts-norm-guard (age)
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :pc) 97)
                   (m5d-vg-test '=== (ts-launch-observe :age) age)
                   (m5d-vg-test '=== (ts-launch-observe :busy) 1)
                   (m5d-vg-test '=== (ts-launch-observe :fault) 0)
                   (m5d-vg-test '=== (ts-control-cancel-form) 0))))
(defun ts-norm-sides (kind)
 (case kind
   (:fetch (list (ts-norm-a "a_operand" t) (ts-norm-a "a_q" nil)))
   (:hold-a (list (ts-norm-a "a_operand" t) (ts-norm-a "a_operand" nil)))
   (:issue (list (ts-norm-lane t) (ts-norm-clamped (ts-norm-a "a_operand" nil))))
   (:hold (list (ts-norm-lane t) (ts-norm-lane nil)))
   (:write (list (ts-head-score-word-form "head_score" 16) (ts-norm-lane nil)))
   (otherwise (list 0 0))))

(defun ts-norm-kind (age)
 (case age (0 :fetch) (1 :hold-a) (2 :issue) (7 :write) (otherwise :hold)))
(defun ts-norm-source (kind)
 (case kind (:fetch (ts-norm-a "a_q" nil))
    ((:issue :hold-a) (ts-norm-a "a_operand" nil)) (otherwise (ts-norm-lane nil))))
(defun ts-norm-width (kind) (if (member-equal kind '(:fetch :hold-a :issue)) 64 16))
(defun ts-norm-enable (age)
 (let ((kind (ts-norm-kind age)))
  (m5d-vg-all (list (ts-norm-guard age)
         (ts-head-clock-sized (ts-norm-width kind) (ts-norm-source kind))))))
(defun ts-norm-output (age actual)
 (let ((pair (ts-norm-sides (ts-norm-kind age)))) (if actual (car pair) (cadr pair))))
(defun ts-norm-qualify (age form)
 (svex-call '?* (list (svex-call '=== (list (ts-norm-enable age) 1)) form 0)))
(defthmd ts-norm-guard-selects-the-output
  (implies (equal (svex-eval (ts-norm-enable age) env) 1)
           (equal (svex-eval (ts-norm-qualify age form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-probability-true-guard-selects-the-expression
                         (en (ts-norm-enable age)) (rhs form)))
           :in-theory (union-theories '(ts-norm-qualify) (theory 'minimal-theory)))))

(local
 (defun ts-norm-prove-output (age name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((a (ts-norm-output age t)) (b (ts-norm-output age nil))
       (lhs (ts-norm-qualify age a)) (rhs (ts-norm-qualify age b))
       (checked (intern-in-package-of-symbol (concatenate 'string (symbol-name name) "-QUALIFIED") name))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(progn
        (local (defthmd ,checked
          (equal (svex-eval (ts-norm-qualify ',age (ts-norm-output ',age t)) env)
                 (svex-eval (ts-norm-qualify ',age (ts-norm-output ',age nil)) env))
          :hints (("Goal"
            :use ((:instance s14-public-verified-outputs-agree
                   (lhs (ts-norm-qualify ',age (ts-norm-output ',age t)))
                   (rhs (ts-norm-qualify ',age (ts-norm-output ',age nil)))
                   (masks nil) (proof ',pf)))
            :in-theory (union-theories
              '((:e ts-norm-output) (:e ts-norm-qualify) (:e s14-public-bit-difference)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                ts-sampler-no-masks-allow-any-environment (:e equal))
              (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))
        (defthmd ,name
          (implies (equal (svex-eval (ts-norm-enable ',age) env) 1)
                   (equal (svex-eval (ts-norm-output ',age t) env)
                          (svex-eval (ts-norm-output ',age nil) env)))
          :hints (("Goal" :use (,checked)
                   :in-theory (union-theories '(ts-norm-guard-selects-the-output)
                                              (theory 'minimal-theory))
                   :do-not '(preprocess) :do-not-induct t))))))))


(make-event (ts-norm-prove-output 0 'ts-norm-fitted-age-0-transition state))
(make-event (ts-norm-prove-output 1 'ts-norm-fitted-age-1-transition state))
(make-event (ts-norm-prove-output 2 'ts-norm-fitted-age-2-transition state))
(make-event (ts-norm-prove-output 3 'ts-norm-fitted-age-3-transition state))
(make-event (ts-norm-prove-output 4 'ts-norm-fitted-age-4-transition state))
(make-event (ts-norm-prove-output 5 'ts-norm-fitted-age-5-transition state))
(make-event (ts-norm-prove-output 6 'ts-norm-fitted-age-6-transition state))
(make-event (ts-norm-prove-output 7 'ts-norm-fitted-age-7-transition state))

(local (defthmd ts-norm-num-eval-equality
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
       svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-norm-num-bitand
  (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-norm-num-eval-select
 (equal (svex-eval (ts-slow-select a b c) env) (4vec-? (svex-eval a env) (svex-eval b env) (svex-eval c env)))
 :hints (("Goal" :in-theory (e/d (ts-slow-select svex-eval svexlist-eval svex-apply) (4vec-?))))))
(local (defthmd ts-norm-num-selected-one-or-zero
 (and (equal (4vec-? 1 a b) (4vec-fix a)) (equal (4vec-? 0 a b) (4vec-fix b)))
 :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))
(local (defthmd ts-norm-num-eval-less-than
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))

(defun ts-norm-live-p (age env)
 (and (equal (svex-eval (ts-launch-observe :pc) env) 97)
      (equal (svex-eval (ts-launch-observe :age) env) age)
      (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-control-cancel-form) env) 0)))
(defun ts-norm-age-p (age) (member-equal age '(0 1 2 3 4 5 6 7)))
(defun ts-norm-current (age env) (svex-eval (ts-norm-source (ts-norm-kind age)) env))

(local (defthmd ts-norm-live-values-set-the-enable
 (implies (and (ts-norm-age-p age) (ts-norm-live-p age env)
               (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
          (equal (svex-eval (ts-norm-enable age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-age-p ts-norm-enable ts-norm-guard ts-norm-live-p ts-norm-current
      ts-norm-kind ts-norm-width ts-product-clock-defined-size-makes-the-test-true ts-norm-num-eval-equality
      m5d-vg-all ts-norm-num-bitand ts-row-eval-of-integer (:e integerp) (:e natp) (:e 4vec-bitand) endp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-norm-every-age-implements-its-data-transfer
 (implies (and (ts-norm-age-p age) (ts-norm-live-p age env)
               (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
    (equal (svex-eval (ts-norm-output age t) env) (svex-eval (ts-norm-output age nil) env)))
 :hints (("Goal" :use (ts-norm-live-values-set-the-enable ts-norm-fitted-age-0-transition ts-norm-fitted-age-1-transition ts-norm-fitted-age-2-transition ts-norm-fitted-age-3-transition ts-norm-fitted-age-4-transition ts-norm-fitted-age-5-transition ts-norm-fitted-age-6-transition ts-norm-fitted-age-7-transition)
    :in-theory (union-theories '(ts-norm-age-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun ts-norm-reference-word (word)
  (loghead 16 (acl2::tp-value :sat (list (list :a (logext 64 word))))))
(local (defthmd ts-norm-sign-extension-denotes-the-signed-input
  (implies (integerp (svex-eval form env))
           (equal (svex-eval (svex-call 'signx (list 64 form)) env) (logext 64 (svex-eval form env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm ts-norm-clipping-is-the-service-sat-instruction
 (let* ((word (loghead 64 word)) (signed (logext 64 word)))
   (equal (if (< signed -32768) 32768 (if (< 32767 signed) 32767 (loghead 16 word)))
          (ts-norm-reference-word word)))
 :rule-classes nil)
(defthmd ts-norm-clamped-word-is-the-reference-result
 (implies (unsigned-byte-p 64 (svex-eval form env))
     (equal (svex-eval (ts-norm-clamped form) env) (ts-norm-reference-word (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-norm-clipping-is-the-service-sat-instruction (word (svex-eval form env))))
        :in-theory (union-theories '(ts-norm-clamped ts-norm-sign-extension-denotes-the-signed-input ts-rng-width-on-an-integer
          ts-norm-num-eval-less-than ts-norm-num-eval-select ts-norm-num-selected-one-or-zero ts-row-eval-of-integer
          acl2::loghead-identity (:e natp) (:e integerp) (:e 4vec-fix) acl2::unsigned-byte-p-forward
          (:t logext) (:t loghead) 4vec-fix car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-norm-observing-the-data-register-reads-the-preceding-write
  (implies (and (member-equal name '(("core" . "a_operand") ("core" . "simple_value")))
                (member-equal width '(16 64)) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-norm-expected (age word)
 (if (member-equal age '(0 1 2)) word (ts-norm-reference-word word)))
(defthmd ts-norm-reference-is-sixteen-bits
 (unsigned-byte-p 16 (ts-norm-reference-word word))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-reference-word bitops::unsigned-byte-p-of-loghead
       (:e nfix) (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory)))))
(local (defthmd ts-norm-known-source-has-the-required-width
 (implies (and (ts-norm-age-p age) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age env) (ts-norm-expected age word)))
          (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-age-p ts-norm-expected ts-norm-kind ts-norm-width
              member-equal ts-norm-reference-is-sixteen-bits car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd ts-norm-fitted-clock-transports-the-reached-word
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-norm-live-p age before) (unsigned-byte-p 64 word)
                 (equal (ts-norm-current age before) (ts-norm-expected age word)))
            (if (equal age 7)
                (equal (svex-eval (ts-head-score-word-form "head_score" 16) before) (ts-norm-reference-word word))
              (equal (ts-norm-current (1+ age) after) (ts-norm-expected (1+ age) word)))))
 :hints (("Goal" :use ((:instance ts-norm-known-source-has-the-required-width (env (ts-row-edge-env rst rx prior)))
                       (:instance ts-norm-every-age-implements-its-data-transfer (env (ts-row-edge-env rst rx prior))))
          :in-theory (union-theories '(ts-norm-age-p ts-norm-expected ts-norm-current ts-norm-kind
                   ts-norm-output ts-norm-source ts-norm-sides ts-norm-a ts-norm-lane
                   ts-norm-clamped-word-is-the-reference-result ts-norm-observing-the-data-register-reads-the-preceding-write
                   member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-norm-clocks-p (age pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) (equal age 8)
   (let* ((p (car pins)) (rst (car p)) (rx (cadr p)))
     (and (ts-norm-age-p age) (bitp rst) (bitp rx) (ts-norm-live-p age (ts-row-edge-env rst rx prior))
          (ts-norm-clocks-p (1+ age) (cdr pins) (ts-row-state-after prior p))))))
(defun ts-norm-final-env (pins prior)
 (if (or (endp pins) (endp (cdr pins))) (ts-row-edge-env (caar pins) (cadar pins) prior)
     (ts-norm-final-env (cdr pins) (ts-row-state-after prior (car pins)))))
(defun ts-norm-walk (age pins prior)
 (declare (xargs :measure (len pins)))
 (if (or (endp pins) (endp (cdr pins))) (list age prior)
     (ts-norm-walk (1+ age) (cdr pins) (ts-row-state-after prior (car pins)))))
(local (defthmd ts-norm-the-last-clock-is-seven
 (implies (and (consp pins) (ts-norm-clocks-p age pins prior))
          (iff (equal age 7) (endp (cdr pins))))
 :hints (("Goal" :expand ((ts-norm-clocks-p age pins prior)
                         (:free (n p) (ts-norm-clocks-p n (cdr pins) p)))
      :in-theory (union-theories '(ts-norm-age-p member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-norm-nonempty-window-supplies-the-next-clock
 (implies (and (consp pins) (ts-norm-clocks-p age pins prior))
   (let ((before (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (and (ts-norm-age-p age) (bitp (caar pins)) (bitp (cadar pins)) (ts-norm-live-p age before)
         (ts-norm-clocks-p (1+ age) (cdr pins) (ts-row-state-after prior (car pins))))))
 :hints (("Goal" :expand ((ts-norm-clocks-p age pins prior)) :in-theory (union-theories '(endp) (theory 'minimal-theory))))))
(local (defthmd ts-norm-current-window-advances-or-emits-the-word
 (implies (and (consp pins) (ts-norm-clocks-p age pins prior) (unsigned-byte-p 64 word)
          (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
   (if (endp (cdr pins))
       (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-row-edge-env (caar pins) (cadar pins) prior))
              (ts-norm-reference-word word))
     (equal (ts-norm-current (1+ age) (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins))))
            (ts-norm-expected (1+ age) word))))
 :hints (("Goal" :use (ts-norm-nonempty-window-supplies-the-next-clock ts-norm-the-last-clock-is-seven
           (:instance ts-norm-fitted-clock-transports-the-reached-word (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins))))
          :in-theory (union-theories '(ts-head-clock-state-after-uses-the-two-pin-bits endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-norm-remaining-clocks-emit-the-saturated-word
 (implies (and (consp pins) (ts-norm-clocks-p age pins prior) (unsigned-byte-p 64 word)
          (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
    (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-norm-final-env pins prior))
           (ts-norm-reference-word word)))
 :hints (("Goal" :induct (ts-norm-walk age pins prior)
   :in-theory (union-theories '((:induction ts-norm-walk) ts-norm-final-env endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-norm-current-window-advances-or-emits-the-word ts-norm-nonempty-window-supplies-the-next-clock)
     :in-theory (union-theories '(ts-norm-final-env endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :use (ts-norm-current-window-advances-or-emits-the-word)
     :in-theory (union-theories '(ts-norm-final-env endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-norm-final-store-bus-from-the-issued-quotient
 (let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior))))
  (implies (and (ts-norm-clocks-p 0 pins prior) (unsigned-byte-p 64 word))
     (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-norm-final-env pins prior))
            (ts-norm-reference-word word))))
 :hints (("Goal" :use ((:instance ts-norm-remaining-clocks-emit-the-saturated-word (age 0)
                   (word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior)))))
         :cases ((consp pins)) :expand ((ts-norm-clocks-p 0 pins prior))
         :in-theory (union-theories '(ts-norm-kind ts-norm-current ts-norm-source ts-norm-expected endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                                 (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd ts-norm-store-bus-has-sixteen-lanes
 (equal (len (ts-head-activation-write-data)) 16)
 :hints (("Goal" :in-theory (union-theories '((:e ts-head-activation-write-data) (:e len) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-norm-fit-write-lane-is-the-indexed-store-bit
 (implies (unsigned-byte-p 4 off)
   (equal (4vec-concat 1 (svex-eval (nth off (ts-head-activation-write-data)) env) 0)
          (4vec-part-select off 1 (svex-eval (ts-head-score-word-form "head_score" 16) env))))
 :hints (("Goal" :use ((:instance ts-sampler-packed-svex-bit-is-the-addressed-term
                           (bits (ts-head-activation-write-data))) ts-norm-store-bus-has-sixteen-lanes
                      (:instance svex-rewrite-top-correct (x (ts-row-pack-bits (ts-head-activation-write-data)))))
    :in-theory (union-theories '(ts-head-activation-write-data ts-head-score-word-form unsigned-byte-p integer-range-p
                         natp (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-norm-word-bit-is-the-primitive-memory-lane
  (implies (and (unsigned-byte-p 6 col) (unsigned-byte-p 4 off))
     (equal (4vec-part-select off 1 (4vec-part-select (* 16 col) 16 word))
            (s14-scratch-vector-bit 16384 (+ (* 16 col) off) word)))
  :hints (("Goal" :in-theory
    (e/d (s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
          2vec-p 2vec->val 4vec-fix bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split
          bitops::logbitp-of-logtail unsigned-byte-p integer-range-p)
         (ash expt floor mod logbitp loghead logtail logapp)))
    (acl2::logbitp-reasoning :prune-examples nil))))

(defthmd ts-norm-result-cell-bit-is-the-routed-write-bit
 (let* ((env (ts-row-edge-env rst rx prior)) (age (svex-eval (ts-head-clock-field :age) env))
        (row (svex-eval (ts-head-clock-field :row) env)) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx) (ts-head-activation-phase-p 97 env)
               (unsigned-byte-p 6 probe) (unsigned-byte-p 4 off))
     (equal (4vec-part-select off 1 (ts-head-activation-column-word probe after))
            (4vec-part-select off 1 (if (and (equal age 7) (equal probe row))
                   (svex-eval (ts-head-score-word-form "head_score" 16) env)
                   (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use (ts-head-activation-normalizer-store-updates-one-column
                 (:instance ts-norm-fit-write-lane-is-the-indexed-store-bit (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-activation-column-word ts-head-activation-memory-lane
                   ts-norm-word-bit-is-the-primitive-memory-lane) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-norm-low-slices (n word)
 (if (zp n) nil (cons (4vec-part-select (1- n) 1 word) (ts-norm-low-slices (1- n) word))))
(fgl::def-fgl-thm ts-norm-sixteen-slices-determine-the-normalization-word
 (let ((a (4vec-concat 16 a 0)) (b (4vec-concat 16 b 0)))
   (implies (equal (ts-norm-low-slices 16 a) (ts-norm-low-slices 16 b)) (equal a b)))
 :rule-classes nil)

(local (defthmd ts-norm-activation-column-is-a-sixteen-bit-slice
 (implies (unsigned-byte-p 6 row)
 (equal (4vec-concat 16 (ts-head-activation-column-word row prior) 0) (ts-head-activation-column-word row prior)))
 :hints (("Goal" :in-theory (e/d (unsigned-byte-p integer-range-p ts-head-activation-column-word 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                             2vec-p 2vec->val bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                        (ash expt floor mod logbitp loghead logtail logapp)))
         (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-norm-defined-store-value-fits-the-write-port
 (implies (unsigned-byte-p 16 data) (equal (4vec-concat 16 data 0) data))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p bitops::logapp-of-j-0)))))
(defthmd ts-norm-physical-store-installs-the-complete-sixteen-bit-word
 (let* ((env (ts-row-edge-env rst rx prior)) (old (ts-head-activation-column-word probe prior))
        (data (svex-eval (ts-head-score-word-form "head_score" 16) env))
        (store (and (equal (svex-eval (ts-head-clock-field :age) env) 7)
                    (equal probe (svex-eval (ts-head-clock-field :row) env))))
        (new (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-head-activation-phase-p 97 env) (unsigned-byte-p 6 probe)
                 (implies store (unsigned-byte-p 16 data)))
            (equal new (if store data old))))
 :hints (("Goal" :use ( (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 0))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 1))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 2))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 3))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 4))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 5))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 6))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 7))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 8))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 9))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 10))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 11))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 12))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 13))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 14))
                (:instance ts-norm-result-cell-bit-is-the-routed-write-bit (off 15))
       (:instance ts-norm-sixteen-slices-determine-the-normalization-word
            (a (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx))))
            (b (if (and (equal (svex-eval (ts-head-clock-field :age) (ts-row-edge-env rst rx prior)) 7)
                        (equal probe (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx prior))))
                   (svex-eval (ts-head-score-word-form "head_score" 16) (ts-row-edge-env rst rx prior))
                   (ts-head-activation-column-word probe prior)))))
     :in-theory (union-theories '(ts-norm-defined-store-value-fits-the-write-port ts-norm-low-slices ts-norm-activation-column-is-a-sixteen-bit-slice
                  ts-probability-integer-address-concat-is-loghead ts-rng-concat-on-integers
                  bitops::logapp-of-j-0 acl2::loghead-identity acl2::unsigned-byte-p-forward (:e integerp) (:e natp)
                  (:e unsigned-byte-p) (:e consp) (:e equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defun ts-norm-address-p (row env)
 (and (equal (svex-eval (ts-head-clock-field :row) env) row)
      (equal (svex-eval (ts-head-clock-field :column) env) 0)))
(defun ts-norm-row-history-p (row pins prior)
 (if (endp pins) t
  (and (ts-norm-address-p row (ts-row-edge-env (caar pins) (cadar pins) prior))
       (ts-norm-row-history-p row (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-norm-address-and-clock-enable-the-actual-normalization-store
 (implies (and (ts-norm-live-p age env) (ts-norm-age-p age) (ts-norm-address-p row env) (unsigned-byte-p 6 row))
          (and (ts-head-activation-phase-p 97 env) (equal (svex-eval (ts-head-clock-field :age) env) age)))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-age-p ts-norm-live-p ts-norm-address-p ts-launch-observe
              ts-head-activation-phase-p ts-head-clock-control-word ts-head-clock-pack-three-bits
              ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e 4vec-concat) (:e integerp) (:e natp)
              (:e unsigned-byte-p) member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
               :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-norm-enclosing-window-updates-the-probed-word-on-its-last-clock
 (implies (and (consp pins) (ts-norm-clocks-p age pins prior) (ts-norm-row-history-p row pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
     (equal (ts-head-activation-column-word probe (ts-row-state-after prior (car pins)))
            (if (and (endp (cdr pins)) (equal probe row)) (ts-norm-reference-word word)
              (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :use (ts-norm-current-window-advances-or-emits-the-word ts-norm-the-last-clock-is-seven
          ts-norm-nonempty-window-supplies-the-next-clock
          (:instance ts-norm-address-and-clock-enable-the-actual-normalization-store (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
          (:instance ts-norm-physical-store-installs-the-complete-sixteen-bit-word (rst (caar pins)) (rx (cadar pins))))
      :expand ((ts-norm-row-history-p row pins prior))
      :in-theory (union-theories '(ts-norm-address-p ts-norm-reference-is-sixteen-bits ts-head-clock-state-after-uses-the-two-pin-bits
                    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-norm-a-reached-saturation-instruction-updates-only-its-addressed-column
 (implies (and (consp pins) (ts-norm-clocks-p age pins prior) (ts-norm-row-history-p row pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
     (equal (ts-head-activation-column-word probe (ts-row-replay pins prior))
            (if (equal probe row) (ts-norm-reference-word word) (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :induct (ts-norm-walk age pins prior)
         :in-theory (union-theories '((:induction ts-norm-walk) ts-row-replay ts-norm-row-history-p endp)
                                  (theory 'minimal-theory)))
         ("Subgoal *1/2" :use (ts-norm-enclosing-window-updates-the-probed-word-on-its-last-clock
                  ts-norm-current-window-advances-or-emits-the-word ts-norm-nonempty-window-supplies-the-next-clock)
          :expand ((ts-norm-row-history-p row pins prior) (ts-row-replay pins prior))
          :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
         ("Subgoal *1/1" :use (ts-norm-enclosing-window-updates-the-probed-word-on-its-last-clock)
          :in-theory (union-theories '(ts-row-replay endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-norm-cursor (age row pos) (list 1 0 97 age row 0 0 0 pos pos))
(fgl::def-fgl-thm ts-norm-sized-coordinates-describe-the-final-saturation-instruction
 (let* ((age (loghead 3 age)) (row (loghead 6 row)) (pos (loghead 7 pos))
        (s (ts-norm-cursor age row pos)))
   (and (ts-body-canonical-active-p s) (equal (car (s14-progress-decode 97 pos)) 10)
        (implies (< age 7) (equal (ts-body-next-coordinate s) (ts-norm-cursor (1+ age) row pos)))))
 :rule-classes nil)
(defthmd ts-norm-the-instruction-stays-on-the-same-column-until-store
 (implies (and (ts-norm-age-p age) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
    (let ((s (ts-norm-cursor age row pos)))
      (and (ts-body-canonical-active-p s) (equal (car (s14-progress-decode 97 pos)) 10)
        (implies (not (equal age 7)) (equal (ts-body-next-coordinate s) (ts-norm-cursor (1+ age) row pos))))))
 :hints (("Goal" :use (ts-norm-sized-coordinates-describe-the-final-saturation-instruction)
    :in-theory (union-theories '(acl2::loghead-identity ts-norm-age-p member-equal (:e loghead) (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                         (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-norm-a-reached-cursor-qualifies-the-fitted-saturation-clock
 (implies (and (equal (ts-body-state env) (ts-norm-cursor age row pos))
               (ts-norm-age-p age) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (equal (svex-eval (ts-control-cancel-form) env) 0))
      (and (ts-norm-live-p age env) (ts-norm-address-p row env) (ts-body-running-defined-p env)))
 :hints (("Goal" :use (ts-norm-the-instruction-stays-on-the-same-column-until-store
      ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor ts-engine-op-is-the-program-opcode
      ts-engine-ready-arithmetic-discharges-the-running-clock-condition)
      :in-theory (union-theories '(ts-norm-cursor ts-norm-live-p ts-norm-address-p ts-launch-observe ts-body-state ts-engine-ready-p
                     cons-equal nth (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-norm-an-uncancelled-clock-advances-to-the-next-age
 (implies (and (equal (ts-body-state (ts-row-edge-env rst rx prior)) (ts-norm-cursor age row pos))
               (ts-norm-age-p age) (not (equal age 7)) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env rst rx prior)) 0))
   (equal (ts-body-state (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
          (ts-norm-cursor (1+ age) row pos)))
 :hints (("Goal" :use (ts-norm-the-instruction-stays-on-the-same-column-until-store
          (:instance ts-norm-a-reached-cursor-qualifies-the-fitted-saturation-clock (env (ts-row-edge-env rst rx prior)))
           ts-body-fitted-clock-advances-the-program-and-decrements-the-budget)
           :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-norm-countdown-describes-the-remaining-edges
 (implies (and (ts-norm-age-p age) (equal (+ age (len pins)) 8))
      (and (consp pins) (equal (+ (1+ age) (len (cdr pins))) 8)
           (iff (equal age 7) (not (consp (cdr pins))))
           (implies (not (equal age 7)) (ts-norm-age-p (1+ age)))))
 :hints (("Goal" :cases ((consp pins) (consp (cdr pins)))
    :expand ((len pins) (len (cdr pins)))
    :in-theory (e/d (ts-norm-age-p member-equal) (len))
    :do-not-induct t))))
(local (defthmd ts-norm-input-sequence-supplies-the-reached-instruction-clock
 (implies (and (ts-norm-age-p age) (equal (+ age (len pins)) 8)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (equal (ts-body-current pins prior) (ts-norm-cursor age row pos))
               (ts-clearing-clock-pins-p pins prior))
   (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)) (after (ts-row-state-after prior (car pins))))
     (and (bitp (caar pins)) (bitp (cadar pins)) (ts-norm-live-p age env) (ts-norm-address-p row env)
          (ts-clearing-clock-pins-p (cdr pins) after)
          (implies (consp (cdr pins)) (equal (ts-body-current (cdr pins) after) (ts-norm-cursor (1+ age) row pos))))))
 :hints (("Goal" :use (ts-norm-countdown-describes-the-remaining-edges
        (:instance ts-norm-a-reached-cursor-qualifies-the-fitted-saturation-clock (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
        (:instance ts-norm-an-uncancelled-clock-advances-to-the-next-age (rst (caar pins)) (rx (cadar pins))
                    (next-rst (caadr pins)) (next-rx (cadadr pins))))
     :expand ((ts-clearing-clock-pins-p pins prior))
     :in-theory (union-theories '(endp ts-body-current ts-head-clock-state-after-uses-the-two-pin-bits) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-norm-the-reached-cursor-supplies-all-eight-clocks-and-the-write-address
 (implies (and (ts-norm-age-p age) (equal (+ age (len pins)) 8)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (equal (ts-body-current pins prior) (ts-norm-cursor age row pos))
               (ts-clearing-clock-pins-p pins prior))
          (and (ts-norm-clocks-p age pins prior) (ts-norm-row-history-p row pins prior)))
 :hints (("Goal" :induct (ts-norm-walk age pins prior) :in-theory (union-theories '((:induction ts-norm-walk)) (theory 'minimal-theory)))
     ("Subgoal *1/2" :use (ts-norm-input-sequence-supplies-the-reached-instruction-clock ts-norm-countdown-describes-the-remaining-edges)
      :expand ((ts-norm-clocks-p age pins prior) (ts-norm-row-history-p row pins prior))
      :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
     ("Subgoal *1/1" :use (ts-norm-input-sequence-supplies-the-reached-instruction-clock ts-norm-countdown-describes-the-remaining-edges)
      :expand ((:free (age p) (ts-norm-clocks-p age pins p)) (:free (age p) (ts-norm-clocks-p age (cdr pins) p))
               (:free (p) (ts-norm-row-history-p row pins p)) (:free (p) (ts-norm-row-history-p row (cdr pins) p)))
      :in-theory (union-theories '(endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-norm-eight-uncancelled-clocks-store-the-reference-saturation
 (let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior))))
  (implies (and (equal (len pins) 8) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 7 pos)
                (equal (ts-body-current pins prior) (ts-norm-cursor 0 row pos))
                (ts-clearing-clock-pins-p pins prior) (unsigned-byte-p 64 word))
     (equal (ts-head-activation-column-word probe (ts-row-replay pins prior))
            (if (equal probe row) (ts-norm-reference-word word) (ts-head-activation-column-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-norm-the-reached-cursor-supplies-all-eight-clocks-and-the-write-address (age 0))
          (:instance ts-norm-countdown-describes-the-remaining-edges (age 0))
          (:instance ts-norm-a-reached-saturation-instruction-updates-only-its-addressed-column (age 0)
           (word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior)))))
       :in-theory (union-theories '(ts-norm-current ts-norm-kind ts-norm-age-p ts-norm-expected ts-norm-source
               (:e ts-norm-age-p) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
