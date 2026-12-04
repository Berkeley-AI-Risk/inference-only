; At any of the 104 original instruction sites, the actual full-board
; writeback bus is its physical selected previous register. Only the PC and
; that register need known bits. All other datapath state can be X or Z.
(in-package "SV")

(include-book "native-scratch-store-mux-gates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthmd s14-scratch-physical-bit-limit-eval
 (implies (natp w) (equal (svex-eval (s14-public-limit-term w x) env) (4vec-concat w (svex-eval x env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-physical-bit-rsh-eval
 (implies (natp w) (equal (svex-eval (svex-call 'rsh (list w x)) env) (4vec-rsh w (svex-eval x env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-runtime-var (equal (svex-eval (svex-var var) env) (svex-env-lookup var env)) :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-scratch-native-contact-includes-the-default-for-absent-names
 (equal (svex-eval (m5d-vg-contact name) (s14-public-native-base rst rx prior))
        (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
 :hints (("Goal" :cases ((svex-lookup name (cadr (s14-machine-tables))))
   :use (m5d-vg-probe-is-the-real-low-half-clock-contact)
   :in-theory (union-theories '(m5d-vg-contact s14-public-native-base s14-public-base-env
    s14-native-half-clock svex-eval-of-svex-compose svex-rewrite-top-correct svex-eval-of-quoted
    svex-env-lookup-of-svex-alist-eval acons car-cons cdr-cons binary-append mv-nth (:e mv-nth)
    (:e svex-quote) (:e svex-kind) (:e svex-quote->val) (:e zp) (:e car) (:e cdr) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-native-pin-total-low-snapshot
 (equal (svex-eval (m5d-kv-pre-pin name) (s14-public-native-base 1 rx prior))
        (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
 :hints (("Goal" :use ((:instance s14-scratch-native-contact-includes-the-default-for-absent-names (rst 1))
    (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment (term (m5d-vg-contact name))))
 :in-theory (union-theories '(m5d-kv-pre-pin) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-concat-term-eval
 (implies (natp n)
 (equal (svex-eval (svex-call 'concat (list n low high)) env)
        (4vec-concat n (svex-eval low env) (svex-eval high env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defun s14-scratch-trace-one-bit-per-step (n) (if (zp n) 0 (1+ (s14-scratch-trace-one-bit-per-step (1- n))))))

(defun s14-scratch-base-register-word (field env)
 (4vec-concat (caddr field) (svex-env-lookup (s14-public-register-key (cadr field)) env) 0))

(defun s14-scratch-result-register-fieldp (field)
 (member-equal field (list (s14-scratch-selected-pc-field)
   (s14-scratch-selected-register-field :fast) (s14-scratch-selected-register-field :product)
    (s14-scratch-selected-register-field :division) (s14-scratch-selected-register-field :root))))

(local (defthmd s14-scratch-selected-fields-have-real-widths
 (implies (s14-scratch-result-register-fieldp f)
  (and (natp (caddr f)) (<= (caddr f) 64) (svar-p (s14-public-register-key (cadr f)))
       (not (equal (s14-public-register-key (cadr f)) "uart_rx_d"))
       (not (equal (s14-public-register-key (cadr f)) "service_rst_n"))
       (not (svex-env-boundp (s14-public-register-key (cadr f)) (cadddr (s14-machine-tables))))))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-result-register-fieldp member-equal
   (:e s14-scratch-selected-pc-field) (:e s14-scratch-selected-register-field) (:e natp) (:e <)
   (:e svex-env-boundp) (:e s14-machine-tables) (:e s14-public-register-key) (:e svar-p)
   (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-register-lookup-through-pin
 (equal (svex-env-lookup k (cons (cons pin v) rest))
  (if (equal (svar-fix k) pin) (4vec-fix v) (svex-env-lookup k rest)))
 :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local (defthmd s14-scratch-picked-register-in-physical-base
 (implies (s14-scratch-result-register-fieldp f)
 (equal (s14-scratch-base-register-word f (s14-public-native-base rst rx prior))
        (s14-scratch-base-register-word f prior)))
 :hints (("Goal" :use (s14-scratch-selected-fields-have-real-widths)
 :in-theory (e/d (s14-scratch-base-register-word s14-public-native-base s14-public-base-env s14-scratch-register-lookup-through-pin
    svex-env-lookup-of-append)
  (s14-machine-tables (:e s14-machine-tables) s14-scratch-result-register-fieldp s14-public-register-key svex-env-lookup
    svex-env-boundp 4vec-concat)) :do-not-induct t))))

(local (defthmd s14-scratch-previous-field-projects-the-prior-register
 (implies (s14-scratch-result-register-fieldp f)
 (equal (svex-eval (s14-public-previous-term f) env) (s14-scratch-base-register-word f env)))
 :hints (("Goal" :use (s14-scratch-selected-fields-have-real-widths)
 :in-theory (union-theories '(s14-public-previous-term s14-scratch-base-register-word
   s14-scratch-runtime-var s14-scratch-physical-bit-limit-eval) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-zero-wire-eval (equal (svex-eval 0 env) 0)
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-natural-previous-width (implies (and (natp n) (not (zp n))) (natp (1- n)))))

(local (defthmd s14-scratch-native-result-expression-denotes-the-observed-complete-bus
 (implies (natp n)
 (equal (svex-eval (s14-scratch-normal-result-term n) (s14-public-native-base 1 rx prior))
    (s14-native-store-result-projection n (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
 :hints (("Goal" :induct (s14-scratch-trace-one-bit-per-step n)
 :expand ((s14-scratch-normal-result-term n) (s14-native-store-result-projection n (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
 :in-theory (union-theories '((:induction s14-scratch-trace-one-bit-per-step) s14-scratch-natural-previous-width
   s14-scratch-zero-wire-eval s14-scratch-concat-term-eval s14-scratch-physical-bit-limit-eval
   s14-scratch-native-pin-total-low-snapshot car-cons cdr-cons (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess)))))

(local (defthmd s14-scratch-pc-class-lookup-bit
 (implies (and (natp pc) (natp n))
  (equal (logbitp pc (s14-scratch-output-class-bits kind n)) (and (< pc n) (equal (s14-scratch-output-operation pc) kind))))
 :hints (("Goal" :induct (s14-scratch-output-class-bits kind n)
  :in-theory (e/d (s14-scratch-output-class-bits bitops::logbitp-of-ash-split)
  (s14-scratch-output-operation logbitp ash)))
  ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local (defthmd s14-scratch-one-shifted-class-bit
 (implies (and (natp pc) (integerp bits))
  (equal (4vec-concat 1 (4vec-rsh pc bits) 0) (if (logbitp pc bits) 1 0)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-rsh 4vec-shift-core bitops::logbitp-of-ash-split bitops::loghead-1-of-logtail)))))

(local (defthmd s14-scratch-rsh-the-constant-class-bit-vector
 (implies (integerp bits)
  (equal (svex-eval (svex-call 'rsh (list shift bits)) env) (4vec-rsh (svex-eval shift env) bits)))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svexlist-eval svex-apply svex-quote->val 4vec-fix 4vec-p)))))

(local (defthmd s14-scratch-class-guard-is-one-at-every-selected-site
 (let ((pc (s14-scratch-base-register-word (s14-scratch-selected-pc-field) env)))
  (implies (and (natp pc) (< pc 104) (equal kind (s14-scratch-output-operation pc)))
    (equal (svex-eval (s14-scratch-selected-guard kind) env) 1)))
 :hints (("Goal" :use ((:instance s14-scratch-pc-class-lookup-bit (pc (s14-scratch-base-register-word (s14-scratch-selected-pc-field) env)) (n 104)))
 :in-theory (union-theories '(s14-scratch-selected-guard s14-scratch-result-register-fieldp member-equal
   s14-scratch-previous-field-projects-the-prior-register s14-scratch-physical-bit-limit-eval s14-scratch-one-shifted-class-bit s14-scratch-rsh-the-constant-class-bit-vector
   (:type-prescription s14-scratch-output-class-bits) car-cons cdr-cons (:e natp) (:e equal))
   (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-selected-classes-and-registers
 (and (member-eq (s14-scratch-output-operation pc) '(:fast :product :division :root))
      (s14-scratch-result-register-fieldp (s14-scratch-selected-register-field kind))
      (s14-scratch-result-register-fieldp (s14-scratch-selected-pc-field)))
 :hints (("Goal" :in-theory (e/d (s14-scratch-output-operation s14-scratch-result-register-fieldp s14-scratch-selected-register-field)
     (nth)) :do-not-induct t))))

(local (defthmd s14-scratch-four-attested-64-bit-arithmetic-gate-laws
 (let ((pair (s14-scratch-normal-check-pair kind 0 64)))
  (implies (and (member-eq kind '(:fast :product :division :root)) (svex-env-boolmasks-ok env (s14-scratch-selected-source-masks kind)))
    (equal (svex-eval (car pair) env) (svex-eval (cadr pair) env))))
 :hints (("Goal" :use (s14-native-fast-selected-result-gate-law s14-native-product-selected-result-gate-law
     s14-native-division-selected-result-gate-law s14-native-root-selected-result-gate-law)
 :in-theory (union-theories '(member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
 :do-not-induct t))))

(local (defthmd s14-scratch-64-bits-of-the-selected-register-are-its-entire-field
 (implies (and (natp width) (<= width 64))
  (equal (4vec-concat 64 (4vec-concat width val 0) 0) (4vec-concat width val 0)))
 :hints (("Goal" :in-theory (enable 4vec-concat bitops::loghead-of-logapp-split)))))

(local (defthmd s14-scratch-selected-register-already-fits-64
 (implies (s14-scratch-result-register-fieldp f)
    (equal (4vec-concat 64 (s14-scratch-base-register-word f env) 0) (s14-scratch-base-register-word f env)))
 :hints (("Goal" :use (s14-scratch-selected-fields-have-real-widths)
      :in-theory (union-theories '(s14-scratch-base-register-word s14-scratch-64-bits-of-the-selected-register-are-its-entire-field) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-when-one
 (implies (equal (svex-eval g env) 1)
    (equal (svex-eval (svex-call '?* (list g x 0)) env) (svex-eval x env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?* 3vec-fix)))))

(local (defthmd s14-scratch-range-zero-at-width-64
 (equal (svex-eval (s14-scratch-selected-range 0 64 x) env)
      (4vec-concat 64 (svex-eval x env) 0))
 :hints (("Goal" :in-theory (e/d (s14-scratch-selected-range s14-scratch-physical-bit-limit-eval s14-scratch-physical-bit-rsh-eval
     4vec-rsh 4vec-shift-core) (svex-eval svex-call s14-public-limit-term 4vec-concat))))))

(local (defthmd s14-scratch-selected-pair-when-the-program-counter-selects-it
 (let* ((base (s14-public-native-base 1 rx prior)) (pc (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior))
       (f (s14-scratch-selected-register-field kind)) (pair (s14-scratch-normal-check-pair kind 0 64)))
  (implies (and (natp pc) (< pc 104) (equal kind (s14-scratch-output-operation pc)))
   (and (equal (svex-eval (car pair) base) (s14-native-store-result-projection 64 (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
        (equal (svex-eval (cadr pair) base) (s14-scratch-base-register-word f prior)))))
 :hints (("Goal" :use ((:instance s14-scratch-class-guard-is-one-at-every-selected-site (env (s14-public-native-base 1 rx prior)))
    (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width (n 64) (w 64)
           (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
    (:instance s14-scratch-selected-fields-have-real-widths (f (s14-scratch-selected-register-field kind)))
    (:instance s14-scratch-64-bits-of-the-selected-register-are-its-entire-field
      (width (caddr (s14-scratch-selected-register-field kind)))
      (val (svex-env-lookup (s14-public-register-key (cadr (s14-scratch-selected-register-field kind))) prior))))
 :in-theory (union-theories '(s14-scratch-normal-check-pair s14-scratch-selected-classes-and-registers
    s14-scratch-picked-register-in-physical-base s14-scratch-previous-field-projects-the-prior-register
    s14-scratch-native-result-expression-denotes-the-observed-complete-bus s14-scratch-range-zero-at-width-64
   s14-scratch-when-one s14-scratch-selected-register-already-fits-64 svex-rewrite-top-correct (:e natp) (:e nfix) (:e equal) (:e binary-+) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-native-writeback-bus-at-every-legal-original-pc-is-its-selected-prior-arithmetic-register
 (let* ((pc (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior)) (kind (s14-scratch-output-operation pc))
   (field (s14-scratch-selected-register-field kind)) (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (implies (and (natp pc) (< pc 104) (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (s14-scratch-selected-source-masks kind)))
    (equal (s14-native-store-result-projection 64 snapshot) (s14-scratch-base-register-word field prior))))
 :hints (("Goal" :use ((:instance s14-scratch-four-attested-64-bit-arithmetic-gate-laws (env (s14-public-native-base 1 rx prior))
    (kind (s14-scratch-output-operation (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior))))
   (:instance s14-scratch-selected-pair-when-the-program-counter-selects-it
    (kind (s14-scratch-output-operation (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior)))))
 :in-theory (union-theories '(s14-scratch-selected-classes-and-registers) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-stored-field-knownp (field prior)
 (4vec-boolmaskp (svex-env-lookup (s14-public-register-key (cadr field)) prior) (logmask (caddr field))))

(local (defthmd s14-scratch-picked-raw-field-in-physical-base
 (implies (s14-scratch-result-register-fieldp f)
 (equal (svex-env-lookup (s14-public-register-key (cadr f)) (s14-public-native-base rst rx prior))
        (svex-env-lookup (s14-public-register-key (cadr f)) prior)))
 :hints (("Goal" :use (s14-scratch-selected-fields-have-real-widths)
 :in-theory (e/d (s14-public-native-base s14-public-base-env s14-scratch-register-lookup-through-pin svex-env-lookup-of-append)
  (s14-machine-tables (:e s14-machine-tables) s14-scratch-result-register-fieldp s14-public-register-key svex-env-lookup svex-env-boundp))
 :do-not-induct t))))

(local (defthmd s14-scratch-all-four-masks-are-valid
 (svar-boolmasks-p (s14-scratch-selected-source-masks kind))
 :hints (("Goal" :cases ((eq kind :product) (eq kind :division) (eq kind :root))
   :in-theory (enable s14-scratch-selected-source-masks s14-scratch-selected-register-field s14-scratch-selected-pc-field)))))

(local (defthmd s14-scratch-real-pc-mask-width (equal (logmask (caddr (s14-scratch-selected-pc-field))) 255)))

(local (defthmd s14-scratch-bitmask-list-of-two-registers
 (let* ((p (s14-scratch-selected-pc-field)) (f (s14-scratch-selected-register-field kind)))
  (implies (and (s14-scratch-stored-field-knownp p prior) (s14-scratch-stored-field-knownp f prior))
   (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) (s14-scratch-selected-source-masks kind))))
 :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks (s14-scratch-selected-source-masks kind))
                            (env (s14-public-native-base rst rx prior)))
    (:instance s14-scratch-selected-fields-have-real-widths (f (s14-scratch-selected-register-field kind)))
    (:instance s14-scratch-selected-fields-have-real-widths (f (s14-scratch-selected-pc-field)))
    s14-scratch-all-four-masks-are-valid s14-scratch-selected-classes-and-registers
    (:instance s14-scratch-picked-raw-field-in-physical-base (f (s14-scratch-selected-pc-field)))
    (:instance s14-scratch-picked-raw-field-in-physical-base (f (s14-scratch-selected-register-field kind))))
  :in-theory (union-theories '(s14-scratch-selected-source-masks s14-scratch-stored-field-knownp svex-env-check-boolmasks
   s14-scratch-picked-raw-field-in-physical-base s14-scratch-selected-classes-and-registers s14-scratch-real-pc-mask-width
   (:e logmask) (:e cdr) (:e car) (:e equal) car-cons cdr-cons (:e svex-env-check-boolmasks))
     (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-only-the-prior-pc-and-chosen-arithmetic-register-need-known-bits-for-the-actual-result-bus
 (let* ((p (s14-scratch-selected-pc-field)) (pc (s14-scratch-base-register-word p prior))
        (f (s14-scratch-selected-register-field (s14-scratch-output-operation pc)))
        (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
   (implies (and (natp pc) (< pc 104) (s14-scratch-stored-field-knownp p prior) (s14-scratch-stored-field-knownp f prior))
     (equal (s14-native-store-result-projection 64 snapshot) (s14-scratch-base-register-word f prior))))
 :hints (("Goal" :use (s14-native-writeback-bus-at-every-legal-original-pc-is-its-selected-prior-arithmetic-register
    (:instance s14-scratch-bitmask-list-of-two-registers (rst 1)
         (kind (s14-scratch-output-operation (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior)))))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))
