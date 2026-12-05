; Prove the fit03 per-head maximum and sum state equations, four store strobes and row addresses across all 22 distributed memories.
(in-package "SV")
(include-book "fitted-trained-tape-through-attention-scores" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-ahead-width (bank) (if (eq bank :max) 48 40))
(defun ts-ahead-path (bank bit)
 (let ((s (if (eq bank :max) "max" "sum")))
   (list* "core" (concatenate 'string s "_mem_" s "_mem_0_" (str::natstr (logtail 2 (nfix bit))) "_s")
           (concatenate 'string "mem" (str::natstr (loghead 2 bit))))))
(defun ts-ahead-ram (bank bit next) (ts-add-reg (ts-ahead-path bank bit) next))
(defun ts-ahead-select (bank bit) (ts-kcell-arg 1 (ts-ahead-ram bank bit t)))
(defun ts-ahead-update (bank bit) (ts-kcell-arg 1 (ts-ahead-select bank bit)))
(defun ts-ahead-enable (bank) (ts-kcell-arg 0 (ts-ahead-select bank 0)))
(defun ts-ahead-address (bank) (ts-kcell-arg 0 (ts-ahead-update bank 0)))
(defun ts-ahead-di (bank bit) (ts-kcell-arg 3 (ts-ahead-update bank bit)))
(defun ts-ahead-form (bank bit)
 (let ((old (ts-ahead-ram bank bit nil)))
   (svex-call 'concat (list 16 (svex-call '?* (list (ts-ahead-enable bank)
      (svex-call 'partinst (list (ts-ahead-address bank) 1 old (ts-ahead-di bank bit))) old)) 0))))
(defun ts-ahead-forms-p (bank n)
 (if (zp n) t (and (hons-equal (ts-ahead-ram bank (1- n) t) (ts-ahead-form bank (1- n)))
      (ts-ahead-forms-p bank (1- n)))))
(local (assert-event (and (ts-ahead-forms-p :max 48) (ts-ahead-forms-p :sum 40))))
(local (defthmd ts-ahead-forms-at
 (implies (and (ts-ahead-forms-p bank n) (natp n) (natp bit) (< bit n)) (equal (ts-ahead-ram bank bit t) (ts-ahead-form bank bit)))
 :hints (("Goal" :induct (ts-ahead-forms-p bank n) :in-theory (e/d (ts-ahead-forms-p natp zp hons-equal) (ts-ahead-ram ts-ahead-form)))
    ("Subgoal *1/2" :cases ((equal bit (1- n))) :do-not-induct t))))
(defthmd ts-ahead-all-88-physical-maximum-and-sum-bitplanes-have-the-mapped-single-address-update
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)))
   (equal (ts-ahead-ram bank bit t) (ts-ahead-form bank bit)))
 :hints (("Goal" :use ((:instance ts-ahead-forms-at (n (ts-ahead-width bank))))
  :in-theory (union-theories '(member-equal (:e ts-ahead-width) (:e ts-ahead-forms-p) (:e natp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ahead-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ahead-storage (bank bit prior) (svex-env-lookup (s14-public-register-key (ts-ahead-path bank bit)) prior))
(defun ts-ahead-bit (bank bit row prior) (4vec-part-select row 1 (ts-ahead-storage bank bit prior)))
(local (defun ts-ahead-names-p (bank n)
 (if (zp n) t (and (ts-head-weight-path-compatible-p (ts-ahead-path bank (1- n))) (ts-ahead-names-p bank (1- n))))))
(local (defthmd ts-ahead-name-at
 (implies (and (ts-ahead-names-p bank n) (natp n) (natp bit) (< bit n)) (ts-head-weight-path-compatible-p (ts-ahead-path bank bit)))
 :hints (("Goal" :induct (ts-ahead-names-p bank n) :in-theory (e/d (ts-ahead-names-p) (ts-ahead-path ts-head-weight-path-compatible-p))))))
(local (defthmd ts-ahead-path-ok
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank))) (ts-head-weight-path-compatible-p (ts-ahead-path bank bit)))
 :hints (("Goal" :use ((:instance ts-ahead-name-at (n (ts-ahead-width bank))))
   :in-theory (union-theories '(member-equal (:e ts-ahead-width) (:e ts-ahead-names-p) (:e natp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ahead-before
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)))
 (equal (svex-eval (ts-ahead-ram bank bit nil) (ts-qn-env pin prior)) (ts-ahead-storage bank bit prior)))
 :hints (("Goal" :use (ts-ahead-path-ok (:instance ts-ahead-old-register-lookup (p pin) (path (ts-ahead-path bank bit))))
      :in-theory (union-theories '(ts-ahead-ram ts-ahead-storage) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahead-after
 (implies (ts-qn-bits-p pin)
 (equal (ts-ahead-storage bank bit (ts-row-state-after prior pin)) (svex-eval (ts-ahead-ram bank bit t) (ts-qn-env pin prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-ahead-path bank bit))
      (rst (car pin)) (rx (cadr pin))))
   :in-theory (union-theories '(ts-ahead-storage ts-row-state-after ts-ahead-ram ts-add-reg ts-qn-bits-p ts-qn-env (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-ahead-eval-update
 (equal (svex-eval (svex-call 'partinst (list addr 1 old data)) env)
   (4vec-part-install (svex-eval addr env) 1 (svex-eval old env) (svex-eval data env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply ts-row-eval-of-integer) (4vec-part-install))))))
(local (defthmd ts-ahead-selected-write
 (implies (bitp (svex-eval en env))
   (equal (svex-eval (svex-call '?* (list en yes no)) env) (if (equal (svex-eval en env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-?* 3vec-?* 4vec-fix)))))
(local (defthmd ts-ahead-framed-probe
 (implies (unsigned-byte-p 4 probe)
     (equal (4vec-part-select probe 1 (4vec-concat 16 word 0)) (4vec-part-select probe 1 word)))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
             2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
           (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-ahead-probe-after-install
 (implies (and (natp wa) (natp probe))
  (equal (4vec-part-select probe 1 (4vec-part-install wa 1 old val))
         (if (equal wa probe) (4vec-part-select 0 1 val) (4vec-part-select probe 1 old))))
 :hints (("Goal" :cases ((equal wa probe) (< wa probe))
          :in-theory (e/d (4vec-part-select 4vec-part-install 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
             2vec-p 2vec->val 2vec bitops::logbitp-of-logapp-split natp bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
           (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-ahead-native-step
 (let ((we (svex-eval (ts-ahead-enable bank) env)) (addr (svex-eval (ts-ahead-address bank) env))
       (old (svex-eval (ts-ahead-ram bank bit nil) env)) (data (svex-eval (ts-ahead-di bank bit) env)))
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)) (bitp we))
    (equal (svex-eval (ts-ahead-ram bank bit t) env) (4vec-concat 16 (if (equal we 1) (4vec-part-install addr 1 old data) old) 0))))
 :hints (("Goal" :use (ts-ahead-all-88-physical-maximum-and-sum-bitplanes-have-the-mapped-single-address-update)
   :in-theory (union-theories '(ts-ahead-form ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-ahead-eval-update ts-ahead-selected-write
     (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahead-probe-result
 (implies (and (unsigned-byte-p 4 probe) (implies (equal we 1) (unsigned-byte-p 4 addr)))
  (equal (4vec-part-select probe 1 (4vec-concat 16 (if (equal we 1) (4vec-part-install addr 1 old data) old) 0))
         (if (and (equal we 1) (equal probe addr)) (4vec-part-select 0 1 data) (4vec-part-select probe 1 old))))
 :hints (("Goal" :use ((:instance ts-ahead-framed-probe (word (if (equal we 1) (4vec-part-install addr 1 old data) old)))
        (:instance ts-ahead-probe-after-install (wa addr) (val data)))
   :cases ((equal we 1)) :in-theory (union-theories '(unsigned-byte-p natp integer-range-p (:e expt) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ahead-one-physical-head-register-file-write-changes-only-the-addressed-row
 (let* ((env (ts-qn-env pin prior)) (en (svex-eval (ts-ahead-enable bank) env)) (addr (svex-eval (ts-ahead-address bank) env)))
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)) (unsigned-byte-p 4 probe)
     (ts-qn-bits-p pin) (bitp en) (implies (equal en 1) (unsigned-byte-p 4 addr)))
   (equal (ts-ahead-bit bank bit probe (ts-row-state-after prior pin))
          (if (and (equal en 1) (equal probe addr)) (4vec-part-select 0 1 (svex-eval (ts-ahead-di bank bit) env))
            (ts-ahead-bit bank bit probe prior)))))
 :hints (("Goal" :use ((:instance ts-ahead-probe-result (addr (svex-eval (ts-ahead-address bank) (ts-qn-env pin prior)))
      (we (svex-eval (ts-ahead-enable bank) (ts-qn-env pin prior))) (old (ts-ahead-storage bank bit prior))
      (data (svex-eval (ts-ahead-di bank bit) (ts-qn-env pin prior)))))
   :cases ((equal (svex-eval (ts-ahead-enable bank) (ts-qn-env pin prior)) 1))
   :in-theory (union-theories '(ts-ahead-bit ts-ahead-before ts-ahead-after ts-ahead-native-step (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-ahead-writers (bank) (if (eq bank :max) '(40 46) '(41 49)))
(defun ts-ahead-strobe (bank)
 (svex-call 'bitand (list (ts-gm-sites (ts-ahead-writers bank)) (m5d-vg-test '=== (ts-launch-observe :age) 7))))
(defun ts-ahead-en-port (bank actual)
 (ts-qd-selected (ts-qa-live) (if actual (ts-ahead-enable bank) (ts-ahead-strobe bank))))
(ts-factor-compare (ts-ahead-en-port :max t) (ts-ahead-en-port :max nil) ts-ahead-maximum-strobe)
(ts-factor-compare (ts-ahead-en-port :sum t) (ts-ahead-en-port :sum nil) ts-ahead-sum-strobe)
(defun ts-ahead-addr-guard (bank)
 (m5d-vg-all (list (ts-qa-live) (ts-ahead-strobe bank) (ts-head-clock-sized 3 (ts-gain-row)))))
(defun ts-ahead-addr-port (bank actual)
 (ts-qd-selected (ts-ahead-addr-guard bank) (if actual (ts-ahead-address bank) (ts-gain-row))))
(ts-factor-compare (ts-ahead-addr-port :max t) (ts-ahead-addr-port :max nil) ts-ahead-maximum-address)
(ts-factor-compare (ts-ahead-addr-port :sum t) (ts-ahead-addr-port :sum nil) ts-ahead-sum-address)

(local (defthmd ts-ahead-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ahead-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ahead-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-ahead-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-ahead-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-ahead-known-equality ts-ahead-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))

(local (defthmd ts-ahead-live-on (implies (ts-qa-clock-p env) (equal (svex-eval (ts-qa-live) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-clock-p ts-qa-live ts-ahead-known-equality ts-ahead-eval-bitand
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
   (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))))))

(defun ts-ahead-write-p (bank env)
 (and (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-ahead-writers bank)) (equal (svex-eval (ts-launch-observe :age) env) 7)))
(local (defthmd ts-ahead-strobe-value
 (implies (member-equal bank '(:max :sum)) (equal (svex-eval (ts-ahead-strobe bank) env) (if (ts-ahead-write-p bank env) 1 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-ahead-write-p ts-ahead-strobe ts-ahead-sites-equality ts-ahead-known-equality ts-ahead-eval-bitand
     ts-row-eval-of-integer member-equal (:e ts-ahead-writers) (:e integer-listp) (:e integerp) (:e 4vec-bitand) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ahead-port-pairs
 (implies (member-equal bank '(:max :sum))
  (and (equal (svex-eval (ts-ahead-en-port bank t) env) (svex-eval (ts-ahead-en-port bank nil) env))
       (equal (svex-eval (ts-ahead-addr-port bank t) env) (svex-eval (ts-ahead-addr-port bank nil) env))))
 :hints (("Goal" :use (ts-ahead-maximum-strobe ts-ahead-sum-strobe ts-ahead-maximum-address ts-ahead-sum-address)
   :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ahead-address-guard-on
 (implies (and (member-equal bank '(:max :sum)) (ts-qa-clock-p env) (ts-ahead-write-p bank env) (unsigned-byte-p 3 (svex-eval (ts-gain-row) env)))
   (equal (svex-eval (ts-ahead-addr-guard bank) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ahead-addr-guard ts-ahead-live-on ts-ahead-strobe-value ts-product-clock-defined-size-makes-the-test-true
   ts-ahead-eval-bitand m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e integerp) (:e natp) (:e 4vec-bitand) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ahead-the-maximum-and-sum-ram-write-only-at-the-four-scheduled-stores-and-address-the-selected-head
 (implies (and (member-equal bank '(:max :sum)) (ts-qa-clock-p env))
   (and (equal (svex-eval (ts-ahead-enable bank) env) (if (ts-ahead-write-p bank env) 1 0))
        (implies (and (ts-ahead-write-p bank env) (unsigned-byte-p 3 (svex-eval (ts-gain-row) env)))
          (equal (svex-eval (ts-ahead-address bank) env) (svex-eval (ts-gain-row) env)))))
 :hints (("Goal" :use (ts-ahead-port-pairs ts-ahead-address-guard-on ts-ahead-live-on)
   :in-theory (union-theories '(ts-ahead-en-port ts-ahead-addr-port ts-ahead-select-true ts-ahead-strobe-value) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-ahead-word (bank n row prior)
 (if (zp n) 0 (4vec-concat (1- n) (ts-ahead-word bank (1- n) row prior) (ts-ahead-bit bank (1- n) row prior))))
(defun ts-ahead-data (bank n env)
 (if (zp n) 0 (4vec-concat (1- n) (ts-ahead-data bank (1- n) env) (4vec-part-select 0 1 (svex-eval (ts-ahead-di bank (1- n)) env)))))
(local (defthmd ts-ahead-head-wide
 (implies (unsigned-byte-p 3 head) (unsigned-byte-p 4 head)) :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ahead-lane-clock
 (let* ((env (ts-qn-env pin prior)) (head (svex-eval (ts-gain-row) env)))
 (implies (and (member-equal bank '(:max :sum)) (ts-qa-clock-p env) (ts-qn-bits-p pin) (natp bit) (< bit (ts-ahead-width bank))
          (unsigned-byte-p 4 probe) (implies (ts-ahead-write-p bank env) (unsigned-byte-p 3 head)))
   (equal (ts-ahead-bit bank bit probe (ts-row-state-after prior pin))
     (if (and (ts-ahead-write-p bank env) (equal probe head)) (4vec-part-select 0 1 (svex-eval (ts-ahead-di bank bit) env)) (ts-ahead-bit bank bit probe prior)))))
 :hints (("Goal" :use (ts-ahead-one-physical-head-register-file-write-changes-only-the-addressed-row
    (:instance ts-ahead-the-maximum-and-sum-ram-write-only-at-the-four-scheduled-stores-and-address-the-selected-head (env (ts-qn-env pin prior)))
    (:instance ts-ahead-head-wide (head (svex-eval (ts-gain-row) (ts-qn-env pin prior)))))
  :cases ((ts-ahead-write-p bank (ts-qn-env pin prior)))
  :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahead-prev
 (implies (and (posp n) (<= n width)) (and (natp (1- n)) (< (1- n) width) (<= (1- n) width)))
 :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
 (let* ((env (ts-qn-env pin prior)) (head (svex-eval (ts-gain-row) env)))
 (implies (and (member-equal bank '(:max :sum)) (ts-qa-clock-p env) (ts-qn-bits-p pin) (natp n) (<= n (ts-ahead-width bank))
          (unsigned-byte-p 4 probe) (implies (ts-ahead-write-p bank env) (unsigned-byte-p 3 head)))
   (equal (ts-ahead-word bank n probe (ts-row-state-after prior pin))
     (if (and (ts-ahead-write-p bank env) (equal probe head)) (ts-ahead-data bank n env) (ts-ahead-word bank n probe prior)))))
 :hints (("Goal" :induct (ts-ahead-word bank n probe prior)
   :in-theory (union-theories '((:induction ts-ahead-word) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-ahead-prev (width (ts-ahead-width bank))) (:instance ts-ahead-lane-clock (bit (1- n))))
    :cases ((and (ts-ahead-write-p bank (ts-qn-env pin prior)) (equal probe (svex-eval (ts-gain-row) (ts-qn-env pin prior)))))
    :expand ((:free (st) (ts-ahead-word bank n probe st)) (:free (env) (ts-ahead-data bank n env)))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((:free (st) (ts-ahead-word bank 0 probe st)) (:free (env) (ts-ahead-data bank 0 env)))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)))))
