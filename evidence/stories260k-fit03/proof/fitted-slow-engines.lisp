; Check both iterative arithmetic engines against the independent digit-clock specification.
(in-package "SV")
(include-book "fitted-sampler-idle" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "slow-clock-schedule" :dir :fit14-health :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-slow-name (root field)
  (case field
    (:busy (if root '("core" "root" . "busy_q") '("core" . "busy_q")))
    (:valid (if root '("core" . "root_valid") '("core" . "div_valid")))
    (otherwise (list* "core" (if root "root" "divider") "iteration_q"))))
(defun ts-slow-width (root field) (if (equal field :iteration) (if root 5 6) 1))
(defun ts-slow-field (root field next)
  (ts-launch-word (ts-slow-width root field) (ts-slow-name root field) next))
(defun ts-slow-select (test yes no) (svex-call '? (list test yes no)))
(defun ts-slow-reference (root field)
 (b* ((busy (ts-slow-field root :busy nil)) (valid (ts-slow-field root :valid nil)) (count (ts-slow-field root :iteration nil))
      (age (ts-launch-observe :age)) (live (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 1)
         (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (car (ts-body-decoder)) (if root 11 9)))))
      (launch (m5d-vg-all (list live (m5d-vg-test '=== age 2) (m5d-vg-test '=== busy 0) (m5d-vg-test '=== valid 0))))
      (terminal (m5d-vg-all (list busy (m5d-vg-test '=== count (if root 22 63)))))
      (consume (m5d-vg-all (list live valid (m5d-vg-test '=== age 127))))
      (item (case field
        (:busy (ts-slow-select launch 1 (ts-slow-select terminal 0 busy)))
        (:valid (ts-slow-select terminal 1 (ts-slow-select consume 0 valid)))
        (otherwise (ts-slow-select launch 0 (ts-slow-select terminal count (ts-slow-select busy
                     (s14-public-limit-term (ts-slow-width root field) (svex-call '+ (list count 1))) count)))))))
    (ts-slow-select (ts-control-cancel-form) 0 item)))
(defun ts-slow-guard (root term)
 (let ((busy (ts-slow-field root :busy nil)) (valid (ts-slow-field root :valid nil)))
  (ts-product-clock-guarded (list 1 8 7 1 1 1 1 (ts-slow-width root :iteration))
   (list (ts-control-cancel-form) (ts-launch-observe :pc) (ts-launch-observe :age) (ts-launch-observe :busy)
         (ts-launch-observe :fault) busy valid (ts-slow-field root :iteration nil))
   (svex-call '?* (list (m5d-vg-test '=== (svex-call 'bitand (list busy valid)) 0) term 0)))))
(defun ts-slow-checked-field (root field name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((lhs (ts-slow-guard root (ts-slow-field root field t))) (rhs (ts-slow-guard root (ts-slow-reference root field)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value `(defthmd ,name (equal (svex-eval (ts-slow-guard ',root (ts-slow-field ',root ',field t)) env)
                               (svex-eval (ts-slow-guard ',root (ts-slow-reference ',root ',field)) env))
      :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
               (lhs (ts-slow-guard ',root (ts-slow-field ',root ',field t))) (rhs (ts-slow-guard ',root (ts-slow-reference ',root ',field)))
               (masks nil) (proof ',pf)))
         :in-theory (union-theories '((:e ts-slow-guard) (:e ts-slow-field) (:e ts-slow-reference)
          (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
          ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))))

(make-event (ts-slow-checked-field t :busy 'ts-slow-fitted-root-busy state))
(make-event (ts-slow-checked-field t :valid 'ts-slow-fitted-root-valid state))
(make-event (ts-slow-checked-field t :iteration 'ts-slow-fitted-root-iteration state))
(make-event (ts-slow-checked-field nil :busy 'ts-slow-fitted-divider-busy state))
(make-event (ts-slow-checked-field nil :valid 'ts-slow-fitted-divider-valid state))
(make-event (ts-slow-checked-field nil :iteration 'ts-slow-fitted-divider-iteration state))

(defun ts-slow-clear-guard (term)
 (svex-call '?* (list (svex-call '=== (list (ts-control-cancel-form) 1)) term 0)))
(defun ts-slow-check-clear (root field name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((lhs (ts-slow-clear-guard (ts-slow-field root field t)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
     (value `(defthmd ,name
        (equal (svex-eval (ts-slow-clear-guard (ts-slow-field ',root ',field t)) env) 0)
        :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
            (lhs (ts-slow-clear-guard (ts-slow-field ',root ',field t))) (rhs 0) (masks nil) (proof ',pf)))
          :in-theory (union-theories '((:e ts-slow-clear-guard) (:e ts-slow-field) (:e s14-public-bit-difference)
             (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
             ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))
(make-event (ts-slow-check-clear t :busy 'ts-slow-clear-root-busy state))
(make-event (ts-slow-check-clear t :valid 'ts-slow-clear-root-valid state))
(make-event (ts-slow-check-clear t :iteration 'ts-slow-clear-root-iteration state))
(make-event (ts-slow-check-clear nil :busy 'ts-slow-clear-divider-busy state))
(make-event (ts-slow-check-clear nil :valid 'ts-slow-clear-divider-valid state))
(make-event (ts-slow-check-clear nil :iteration 'ts-slow-clear-divider-iteration state))

(local
 (defthmd ts-slow-eval-test
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
       svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defun ts-slow-all-values (terms env)
   (if (endp terms) 1
     (4vec-bitand (svex-eval (car terms) env)
                  (ts-slow-all-values (cdr terms) env)))))

(local
 (defthmd ts-slow-eval-all
   (equal (svex-eval (m5d-vg-all terms) env) (ts-slow-all-values terms env))
   :hints (("Goal" :induct (len terms)
     :in-theory (e/d (ts-slow-all-values m5d-vg-all svex-eval svexlist-eval
                      svex-apply svex-kind svex-quote->val)
                     (4vec-bitand))))))


(local (defthmd ts-slow-increment-a-defined-counter
 (implies (and (natp width) (integerp (svex-eval value env)))
   (equal (svex-eval (s14-public-limit-term width (svex-call '+ (list value 1))) env)
          (loghead width (1+ (svex-eval value env)))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-plus 4vec-concat
     2vec-p 2vec->val 2vec 4vec) :do-not-induct t))))
(defthmd ts-slow-reading-an-engine-register-observes-the-preceding-write
  (implies (and (member-equal name '(("core" "root" . "busy_q") ("core" . "busy_q") ("core" . "root_valid") ("core" . "div_valid") ("core" "root" . "iteration_q") ("core" "divider" . "iteration_q")))
                (member-equal width '(1 5 6)) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-slow-actual-edge-observes-the-next-engine-field
 (implies (and (booleanp root) (member-equal field '(:busy :valid :iteration)) (bitp rst) (bitp rx))
   (equal (svex-eval (ts-slow-field root field nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
          (svex-eval (ts-slow-field root field t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :cases (root)
    :in-theory (union-theories '(ts-slow-field ts-slow-name ts-slow-width ts-slow-reading-an-engine-register-observes-the-preceding-write
          member-equal booleanp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t)))

(defun ts-slow-input-ready-p (root env)
 (let ((busy (svex-eval (ts-slow-field root :busy nil) env))
       (valid (svex-eval (ts-slow-field root :valid nil) env)))
  (and (bitp (svex-eval (ts-control-cancel-form) env))
       (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
       (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
       (bitp (svex-eval (ts-launch-observe :busy) env)) (bitp (svex-eval (ts-launch-observe :fault) env))
       (bitp busy) (bitp valid) (not (and (equal busy 1) (equal valid 1)))
       (unsigned-byte-p (ts-slow-width root :iteration) (svex-eval (ts-slow-field root :iteration nil) env)))))
(local (defthmd ts-slow-bitand
  (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-slow-select-with-positive-bit
 (implies (equal (svex-eval a env) 1)
   (equal (svex-eval (svex-call '?* (list a b c)) env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*)))))
(local (defthmd ts-slow-guard-selects-a-defined-engine-transition
 (implies (ts-slow-input-ready-p root env)
       (equal (svex-eval (ts-slow-guard root term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-slow-input-ready-p ts-slow-guard
          ts-product-clock-defined-operands-select-the-term ts-product-clock-defined-operands-p
          ts-slow-eval-test ts-slow-select-with-positive-bit ts-head-clock-eval-boolean-mux ts-slow-width
          ts-head-clock-eval-constant-test ts-slow-bitand ts-row-eval-of-integer
          endp (:e natp) (:e integerp) bitp (:e 4vec-bitand) (:e unsigned-byte-p) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
            (theory 'minimal-theory)) :do-not-induct t))))
(defthmd ts-slow-engine-fields-agree-with-their-expected-transition
 (implies (and (booleanp root) (member-equal field '(:busy :valid :iteration)) (ts-slow-input-ready-p root env))
   (equal (svex-eval (ts-slow-field root field t) env) (svex-eval (ts-slow-reference root field) env)))
 :hints (("Goal" :cases (root)
   :use (ts-slow-fitted-root-busy ts-slow-fitted-root-valid ts-slow-fitted-root-iteration ts-slow-fitted-divider-busy ts-slow-fitted-divider-valid ts-slow-fitted-divider-iteration)
   :in-theory (union-theories '(ts-slow-guard-selects-a-defined-engine-transition booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-slow-reset-or-cancel-clears-both-engines-on-the-real-edge
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (booleanp root) (member-equal field '(:busy :valid :iteration)) (bitp rst) (bitp rx)
                (equal (svex-eval (ts-control-cancel-form) before) 1))
           (equal (svex-eval (ts-slow-field root field nil) after) 0)))
 :hints (("Goal" :cases (root)
   :use (ts-slow-actual-edge-observes-the-next-engine-field (:instance ts-slow-clear-root-busy (env (ts-row-edge-env rst rx prior)))
            (:instance ts-slow-clear-root-valid (env (ts-row-edge-env rst rx prior)))
            (:instance ts-slow-clear-root-iteration (env (ts-row-edge-env rst rx prior)))
            (:instance ts-slow-clear-divider-busy (env (ts-row-edge-env rst rx prior)))
            (:instance ts-slow-clear-divider-valid (env (ts-row-edge-env rst rx prior)))
            (:instance ts-slow-clear-divider-iteration (env (ts-row-edge-env rst rx prior))))
   :in-theory (union-theories '(ts-slow-clear-guard ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
           booleanp member-equal (:e integerp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-slow-state (root env)
 (list (svex-eval (ts-slow-field root :busy nil) env) (svex-eval (ts-slow-field root :valid nil) env)
       (svex-eval (ts-slow-field root :iteration nil) env)))
(defun ts-slow-service-active-p (root env)
 (and (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (ts-engine-op env) (if root 11 9))))
(defun ts-slow-service-next (root env)
 (let ((age (svex-eval (ts-launch-observe :age) env)) (s (ts-slow-state root env)) (live (ts-slow-service-active-p root env)))
  (if (equal (svex-eval (ts-control-cancel-form) env) 1) '(0 0 0)
    (acl2::m5d-slow-age-clock (if root 22 63) (car s) (cadr s) (caddr s)
             (and live (equal age 2)) (and live (equal age 127))))))
(local (defthmd ts-slow-one-more-digit-fits
 (implies (and (booleanp root) (unsigned-byte-p (if root 5 6) x) (< x (if root 22 63)))
    (equal (loghead (if root 5 6) (+ 1 x)) (+ 1 x)))
 :hints (("Goal" :cases (root) :in-theory (enable acl2::loghead-identity integer-range-p unsigned-byte-p)))))
(local (defthmd ts-slow-nonlast-bounded-counter-is-below-its-terminal
 (implies (and (<= x term) (not (equal x term)) (integerp x) (integerp term)) (< x term))
 :hints (("Goal" :in-theory (theory 'minimal-theory)))))
(local (defthmd ts-slow-evaluate-a-control-mux
 (equal (svex-eval (ts-slow-select a b c) env)
        (4vec-? (svex-eval a env) (svex-eval b env) (svex-eval c env)))
 :hints (("Goal" :in-theory (e/d (ts-slow-select svex-eval svexlist-eval svex-apply) (4vec-?))))))
(local (defthmd ts-slow-select-defined-controls
 (and (equal (4vec-? 1 b c) (4vec-fix b)) (equal (4vec-? 0 b c) (4vec-fix c)))
 :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))
(local (defthmd ts-slow-integer-is-its-four-valued-fix
 (implies (integerp x) (equal (4vec-fix x) x))
 :hints (("Goal" :in-theory (enable 4vec-fix 4vec-p)))))
(local (defthmd ts-slow-increment-the-last-nonterminal-digit
 (and (implies (and (integerp x) (<= 0 x) (<= x 63) (not (equal x 63)))
               (equal (loghead 6 (+ 1 x)) (+ 1 x)))
      (implies (and (integerp x) (<= 0 x) (<= x 22) (not (equal x 22)))
               (equal (loghead 5 (+ 1 x)) (+ 1 x))))
 :hints (("Goal" :in-theory (enable acl2::loghead-identity unsigned-byte-p integer-range-p)))))
(defthmd ts-slow-engine-reference-is-the-independent-digit-clock
 (let* ((s (ts-slow-state root env)) (expected (ts-slow-service-next root env)))
  (implies (and (booleanp root) (member-equal field '(:busy :valid :iteration)) (ts-slow-input-ready-p root env)
                (implies (equal (car s) 1) (<= (caddr s) (if root 22 63))))
           (equal (svex-eval (ts-slow-reference root field) env)
                  (case field (:busy (car expected)) (:valid (cadr expected)) (otherwise (caddr expected))))))
 :hints (("Goal" :cases (root)
    :in-theory (union-theories '(ts-slow-reference ts-slow-service-next ts-slow-input-ready-p ts-slow-state ts-slow-service-active-p
       acl2::m5d-slow-age-clock ts-engine-op ts-slow-width ts-slow-integer-is-its-four-valued-fix ts-slow-increment-the-last-nonterminal-digit (:type-prescription acl2::loghead-type) ts-slow-evaluate-a-control-mux ts-slow-select-defined-controls 4vec-fix-of-4vec (:type-prescription svex-eval) (:e 4vec-?) (:e 4vec-fix) ts-slow-eval-test ts-slow-eval-all ts-slow-all-values
       ts-slow-increment-a-defined-counter ts-slow-one-more-digit-fits ts-slow-nonlast-bounded-counter-is-below-its-terminal
       bitp endp booleanp member-equal (:compound-recognizer acl2::natp-compound-recognizer)
       unsigned-byte-p integer-range-p (:e expt) (:e 4vec-bitand) (:e bitp) (:e integerp) (:e <) ts-row-eval-of-integer car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-slow-service-transition-is-a-three-word-list
 (let ((x (ts-slow-service-next root env))) (equal (list (car x) (cadr x) (caddr x)) x))
 :hints (("Goal" :in-theory (union-theories '(ts-slow-service-next acl2::m5d-slow-age-clock car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
        :do-not-induct t))))
(defthmd ts-slow-fitted-registers-take-one-independent-arithmetic-clock
 (let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (s (ts-slow-state root before)))
  (implies (and (booleanp root) (bitp rst) (bitp rx) (ts-slow-input-ready-p root before)
                (implies (equal (car s) 1) (<= (caddr s) (if root 22 63))))
           (equal (ts-slow-state root after) (ts-slow-service-next root before))))
 :hints (("Goal" :use ((:instance ts-slow-actual-edge-observes-the-next-engine-field (field :busy))
      (:instance ts-slow-engine-fields-agree-with-their-expected-transition (field :busy) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-slow-engine-reference-is-the-independent-digit-clock (field :busy) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-slow-actual-edge-observes-the-next-engine-field (field :valid))
      (:instance ts-slow-engine-fields-agree-with-their-expected-transition (field :valid) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-slow-engine-reference-is-the-independent-digit-clock (field :valid) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-slow-actual-edge-observes-the-next-engine-field (field :iteration))
      (:instance ts-slow-engine-fields-agree-with-their-expected-transition (field :iteration) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-slow-engine-reference-is-the-independent-digit-clock (field :iteration) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-slow-service-transition-is-a-three-word-list (env (ts-row-edge-env rst rx prior))))
   :in-theory (union-theories '(ts-slow-state car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-slow-the-cancel-or-reset-signal-initializes-every-engine-control
 (implies (and (booleanp root) (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env rst rx prior)) 1))
   (equal (ts-slow-state root (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))) '(0 0 0)))
 :hints (("Goal" :use ((:instance ts-slow-reset-or-cancel-clears-both-engines-on-the-real-edge (field :busy))
      (:instance ts-slow-reset-or-cancel-clears-both-engines-on-the-real-edge (field :valid))
      (:instance ts-slow-reset-or-cancel-clears-both-engines-on-the-real-edge (field :iteration)))
  :in-theory (union-theories '(ts-slow-state car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
