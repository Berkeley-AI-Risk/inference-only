(in-package "SV")

(include-book "source-divider-intake" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-stored-operand-bank-p (bank)
  (member-equal bank '(:token :ss :den :a :b :c :e :best :winner :x :n :q :k :v :out :score :prob :max :sum :att :gate :up :logit)))
(defund s260-stored-operand-width (bank) (caddr (assoc-eq bank *s14-operand-ports*)))
(defund s260-stored-operand-paths (bank) (list (cons "core" (cadr (assoc-eq bank *s14-operand-ports*)))))
(defund s260-stored-operand-pin (bank snapshot) (s260-core-pin (cadr (assoc-eq bank *s14-operand-ports*)) snapshot))
(defund s260-saved-stored-operand (bank state0 fixed) (car (s260-register-view (s260-stored-operand-paths bank) state0 fixed)))
(defthmd s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
 (implies (s260-stored-operand-bank-p bank)
  (b* ((width (s260-stored-operand-width bank)) (paths (s260-stored-operand-paths bank)) (row (s260-ordinary-description bank)))
    (and (posp width) (if (s260-scalar-key-p bank)
          (and (not row) (equal width (s260-scalar-width bank)) (equal (s260-scalar-sampled-word bank t snapshot) (s260-stored-operand-pin bank snapshot)))
          (and row (posp (caddr row)) (equal width (cadr row)) (equal (s260-ordinary-q bank snapshot) (s260-stored-operand-pin bank snapshot))))
       (s260-high-regs-preserved-p paths (cadr (s260-machine)) (car (s260-machine))) (s260-low-regs-ignore-rx-p paths (cadr (s260-machine))))))
 :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den) (equal bank :a) (equal bank :b) (equal bank :c) (equal bank :e) (equal bank :best) (equal bank :winner) (equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate) (equal bank :up) (equal bank :logit)) :do-not '(preprocess)
    :in-theory (union-theories '(s260-stored-operand-bank-p s260-stored-operand-width s260-stored-operand-paths s260-stored-operand-pin
      s260-scalar-sampled-word s260-ordinary-q s260-core-pin s260-pin
      (:e svar) (:e s260-array-q-key) (:e s260-scalar-width) (:e s260-scalar-output-name) (:e s260-scalar-key-p) (:e s260-ordinary-description)
      (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p) (:e s260-machine) (:e assoc-equal)
      member-equal (:e posp) (:e equal) (:e car) (:e cdr) (:e cons) (:e consp) car-cons cdr-cons)
     (theory 'minimal-theory)))))
(defthmd s260-stored-read-port-sample
 (equal (s260-port-values (s260-stored-operand-paths bank) snapshot) (list (s260-stored-operand-pin bank snapshot)))
 :hints (("Goal" :in-theory (enable s260-stored-operand-paths s260-stored-operand-pin s260-core-pin s260-pin s260-port-values))))
(defthmd s260-stored-operand-register-carries-between-samples
 (b* (((mv next pre post) (s260-service-rise prior pins fixed)) ((mv & pres posts) (s260-instrumented-rise prior pins fixed)))
  (implies (s260-stored-operand-bank-p bank)
    (and (equal (s260-saved-stored-operand bank next fixed) (s260-stored-operand-pin bank post))
         (equal (s260-stored-operand-pin bank posts) (s260-stored-operand-pin bank post))
         (equal (s260-stored-operand-pin bank pres) (s260-stored-operand-pin bank pre))
         (implies (equal (car pins) 1) (equal (s260-stored-operand-pin bank pre) (s260-saved-stored-operand bank prior fixed))))))
 :hints (("Goal" :use (s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
     (:instance s260-saved-registers-match-last-edge (paths (s260-stored-operand-paths bank)))
     (:instance s260-released-pre-matches-saved-registers (paths (s260-stored-operand-paths bank)))
     (:instance s260-original-groups-on-both-edges (paths (s260-stored-operand-paths bank))))
   :in-theory (union-theories '(s260-high-regs-preserved-p s260-saved-stored-operand s260-stored-read-port-sample
               cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-keeping-the-low-bits-of-an-encoded-operand
 (implies (posp width)
  (and (equal (4vec-zero-ext width (loghead width value)) (loghead width value))
       (equal (4vec-concat width (loghead width value) 0) (loghead width value))))
 :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))))
(defthmd s260-all-stored-operand-registers-hold-on-the-clock-between-fetch-and-issue
 (b* ((pins (list 1 rx)) ((mv & pre post) (s260-service-rise prior pins fixed)) (width (s260-stored-operand-width bank)))
  (implies (and (s260-stored-operand-bank-p bank) (bitp rx) (s260-core-matches-running-model prior fixed s rom)
        (s260-compute-edge-permitted-p pre) (equal (acl2::tp-get :age s) 1)
        (equal (s260-stored-operand-pin bank pre) (loghead width value)))
     (equal (s260-stored-operand-pin bank post) (loghead width value))))
 :hints (("Goal" :cases ((s260-scalar-key-p bank)) :do-not '(preprocess)
    :use (stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result
      (:instance stories260k-rtl-on-a-running-clock-the-fourteen-ordinary-arrays-read-and-update-the-words-selected-by-the-reference-transaction (probe 0))
      (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers (snapshot (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers (snapshot (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-keeping-the-low-bits-of-an-encoded-operand (width (s260-stored-operand-width bank))))
    :in-theory (union-theories '(posp (:e natp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm s260-fetched-scalar-or-scratch-word-is-still-on-the-input-at-issue
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
      ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (fetch (mv-nth 2 (s260-instrumented-rise prior p0 fixed))) (issue (mv-nth 1 (s260-service-rise s2 p2 fixed)))
      (width (s260-stored-operand-width bank)))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (s260-stored-operand-bank-p bank)
       (s260-core-matches-running-model prior fixed s rom) (equal (acl2::tp-get :age s) 0)
       (s260-compute-edge-permitted-p pre0) (not (s260-reference-cancel-p s)) (s260-compute-edge-permitted-p pre1)
       (equal (s260-stored-operand-pin bank fetch) (loghead width value)))
    (equal (s260-stored-operand-pin bank issue) (loghead width value))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance s260-synchronized-intake-clock (rx fetch-rx))
    (:instance s260-stored-operand-register-carries-between-samples (pins (list 1 fetch-rx)))
    (:instance s260-stored-operand-register-carries-between-samples (pins (list 1 wait-rx)) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))))
    (:instance s260-stored-operand-register-carries-between-samples (pins (list 1 issue-rx)) (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) (list 1 wait-rx) fixed))))
    (:instance s260-all-stored-operand-registers-hold-on-the-clock-between-fetch-and-issue (rx wait-rx) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
    :in-theory (union-theories '((:e natp) (:e <) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-signed-port-term-denotes-the-full-64-bit-argument
 (implies (and (stringp name) (posp width))
  (equal (svex-eval (svex-rewrite-top (svex-call 'concat (list 64 (svex-call 'signx (list width name)) 0))) env)
         (s260-signed-bus width (svex-env-lookup name env))))
 :hints (("Goal" :in-theory (e/d (s260-signed-bus svex-eval svexlist-eval svex-apply s260-literal-word-evaluates s260-string-wire-denotes posp)
          (svex-env-lookup 4vec-concat 4vec-sign-ext)) :do-not-induct t)))
(defthmd s260-operand-environment-reads-each-stored-register
 (let* ((row (assoc-eq bank *s14-operand-ports*)) (name (cadr row)))
  (implies (s260-stored-operand-bank-p bank)
    (and row (stringp name) (posp (caddr row)) (not (eq bank :rom)) (not (equal bank nil))
         (equal (svex-env-lookup name (s260-operand-pin-env snapshot)) (s260-stored-operand-pin bank snapshot)))))
 :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den) (equal bank :a) (equal bank :b) (equal bank :c) (equal bank :e) (equal bank :best) (equal bank :winner) (equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate) (equal bank :up) (equal bank :logit)) :in-theory (enable s260-stored-operand-bank-p s260-stored-operand-pin s260-operand-pin-env s260-core-pin
           s260-pin s260-port-values s260-operand-paths s260-operand-sources svex-env-lookup))))
(defthmd s260-operand-port-row-fields
 (and (equal (nth 1 row) (cadr row)) (equal (nth 2 row) (caddr row)))
 :hints (("Goal" :in-theory (enable nth))))
(defthmd s260-template-of-a-stored-operand-reads-the-measured-register
 (b* ((bank (car arg)) (width (s260-stored-operand-width bank)))
  (implies (and (consp arg) (s260-stored-operand-bank-p bank))
    (equal (svex-eval (s14-operand-expression arg) (s260-operand-pin-env snapshot))
           (s260-signed-bus width (s260-stored-operand-pin bank snapshot)))))
 :hints (("Goal" :use ((:instance s260-operand-environment-reads-each-stored-register (bank (car arg)))
    (:instance s260-signed-port-term-denotes-the-full-64-bit-argument (width (caddr (assoc-eq (car arg) *s14-operand-ports*)))
      (name (cadr (assoc-eq (car arg) *s14-operand-ports*))) (env (s260-operand-pin-env snapshot))))
    :in-theory (union-theories '(s260-operand-port-row-fields s14-operand-expression s14-read-bank s260-stored-operand-width eq eql (:e consp) (:e equal))
       (theory 'minimal-theory)))))
(defun s260-operand-index-induction (n index args)
 (if (or (zp n) (zp index) (atom args)) nil (s260-operand-index-induction (1- n) (1- index) (cdr args))))
(defthmd s260-one-position-in-the-decoded-argument-buses
 (implies (and (natp index) (natp n) (< index n) (< index (len args)))
   (equal (nth index (svexlist-eval (s14-expected-issue-args args n) env)) (svex-eval (s14-operand-expression (nth index args)) env)))
 :hints (("Goal" :induct (s260-operand-index-induction n index args)
   :in-theory (e/d (s14-expected-issue-args s260-operand-index-induction svexlist-eval nth len) (svex-eval s14-operand-expression)))))
(defthm s260-a-stored-argument-of-any-instruction-is-wired-to-the-bus-at-its-own-position
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (pc (s260-core-pin "pc" pre))
      (args (cddr (s260-address-instruction pc))) (arg (nth index args)) (bank (car arg)))
  (implies (and (bitp rx) (natp pc) (< pc 104) (natp index) (< index 4) (< index (len args)) (consp arg) (s260-stored-operand-bank-p bank))
    (equal (nth index (s260-port-values (s260-operand-outputs) pre)) (s260-signed-bus (s260-stored-operand-width bank) (s260-stored-operand-pin bank pre)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-issue-arguments-select-each-reference-operand-in-order (pins (list 1 rx)))
   (:instance s260-one-position-in-the-decoded-argument-buses (n 4) (args (cddr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))) (env (s260-operand-pin-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
   (:instance s260-template-of-a-stored-operand-reads-the-measured-register (arg (nth index (cddr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))) (snapshot (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
  :in-theory (union-theories '(s260-address-instruction s260-core-pin s260-pin s260-bit-pins-are-four-state (:e natp) (:e 4vec-p) car-cons cdr-cons)
     (theory 'minimal-theory)))) :rule-classes nil)
