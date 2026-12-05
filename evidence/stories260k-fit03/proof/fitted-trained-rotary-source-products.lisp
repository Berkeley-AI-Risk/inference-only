; Multiply the original even or odd Q/K word and its trained sine or cosine coefficient through the mapped DSP inputs.
(in-package "SV")
(include-book "fitted-trained-rotary-coefficient-reads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-rq-bank (pc) (if (member-equal pc '(22 23 24 25)) :q :k))
(defun ts-rq-width (pc) (if (equal (ts-rq-bank pc) :q) 5 4))
(defun ts-rq-parity (pc) (if (member-equal pc '(23 25 31 33)) 1 0))
(defun ts-rq-index (pc row) (logapp 1 (ts-rq-parity pc) row))
(defun ts-rq-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized (ts-rq-width pc) (ts-gain-row)))))
(defun ts-rq-expected (pc)
 (svex-call 'concat (list 5 0 (svex-call 'concat (list 1 (ts-rq-parity pc) (s14-public-limit-term (ts-rq-width pc) (ts-gain-row)))))))
(defun ts-rq-port (pc age address actual)
 (ts-qd-selected (ts-rq-guard pc age)
    (if address (if actual (ts-fr-base (ts-rq-bank pc) nil) (ts-rq-expected pc))
                (if actual (ts-fr-enable (ts-rq-bank pc) nil) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-rq-port 22 0 t t) (ts-rq-port 22 0 t nil) ts-rq-22-base)
(ts-factor-compare (ts-rq-port 22 0 nil t) (ts-rq-port 22 0 nil nil) ts-rq-22-enable)
(ts-factor-compare (ts-rq-port 22 1 nil t) (ts-rq-port 22 1 nil nil) ts-rq-22-hold)
(ts-factor-compare (ts-rq-port 23 0 t t) (ts-rq-port 23 0 t nil) ts-rq-23-base)
(ts-factor-compare (ts-rq-port 23 0 nil t) (ts-rq-port 23 0 nil nil) ts-rq-23-enable)
(ts-factor-compare (ts-rq-port 23 1 nil t) (ts-rq-port 23 1 nil nil) ts-rq-23-hold)
(ts-factor-compare (ts-rq-port 24 0 t t) (ts-rq-port 24 0 t nil) ts-rq-24-base)
(ts-factor-compare (ts-rq-port 24 0 nil t) (ts-rq-port 24 0 nil nil) ts-rq-24-enable)
(ts-factor-compare (ts-rq-port 24 1 nil t) (ts-rq-port 24 1 nil nil) ts-rq-24-hold)
(ts-factor-compare (ts-rq-port 25 0 t t) (ts-rq-port 25 0 t nil) ts-rq-25-base)
(ts-factor-compare (ts-rq-port 25 0 nil t) (ts-rq-port 25 0 nil nil) ts-rq-25-enable)
(ts-factor-compare (ts-rq-port 25 1 nil t) (ts-rq-port 25 1 nil nil) ts-rq-25-hold)
(ts-factor-compare (ts-rq-port 30 0 t t) (ts-rq-port 30 0 t nil) ts-rq-30-base)
(ts-factor-compare (ts-rq-port 30 0 nil t) (ts-rq-port 30 0 nil nil) ts-rq-30-enable)
(ts-factor-compare (ts-rq-port 30 1 nil t) (ts-rq-port 30 1 nil nil) ts-rq-30-hold)
(ts-factor-compare (ts-rq-port 31 0 t t) (ts-rq-port 31 0 t nil) ts-rq-31-base)
(ts-factor-compare (ts-rq-port 31 0 nil t) (ts-rq-port 31 0 nil nil) ts-rq-31-enable)
(ts-factor-compare (ts-rq-port 31 1 nil t) (ts-rq-port 31 1 nil nil) ts-rq-31-hold)
(ts-factor-compare (ts-rq-port 32 0 t t) (ts-rq-port 32 0 t nil) ts-rq-32-base)
(ts-factor-compare (ts-rq-port 32 0 nil t) (ts-rq-port 32 0 nil nil) ts-rq-32-enable)
(ts-factor-compare (ts-rq-port 32 1 nil t) (ts-rq-port 32 1 nil nil) ts-rq-32-hold)
(ts-factor-compare (ts-rq-port 33 0 t t) (ts-rq-port 33 0 t nil) ts-rq-33-base)
(ts-factor-compare (ts-rq-port 33 0 nil t) (ts-rq-port 33 0 nil nil) ts-rq-33-enable)
(ts-factor-compare (ts-rq-port 33 1 nil t) (ts-rq-port 33 1 nil nil) ts-rq-33-hold)

(local (defthmd ts-rq-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rq-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-rq-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-rq-known-equality m5d-vg-all ts-rq-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(defun ts-rq-clock-p (pc bank age index env)
 (let ((pair (svex-eval (ts-gain-row) env)))
 (and (member-equal pc *ts-rtr-sites*) (member-equal age '(0 1)) (ts-factor-clock-p pc age env)
      (equal bank (ts-rq-bank pc)) (unsigned-byte-p (ts-rq-width pc) pair)
      (equal index (ts-rq-index pc pair)))))
(local (defthmd ts-rq-guard-on
 (implies (ts-rq-clock-p pc bank age index env) (equal (svex-eval (ts-rq-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rq-clock-p ts-rq-guard ts-rq-cursor-value m5d-vg-all ts-rq-eval-bitand
       ts-product-clock-defined-size-makes-the-test-true ts-row-eval-of-integer member-equal car-cons cdr-cons endp
       ts-rq-width ts-rq-bank (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-cones
 (implies (and (member-equal pc *ts-rtr-sites*) (member-equal age '(0 1)) (implies address (equal age 0)) (booleanp address))
 (equal (svex-eval (ts-rq-port pc age address t) env) (svex-eval (ts-rq-port pc age address nil) env)))
 :hints (("Goal" :use (ts-rq-22-base ts-rq-22-enable ts-rq-22-hold ts-rq-23-base ts-rq-23-enable ts-rq-23-hold ts-rq-24-base ts-rq-24-enable ts-rq-24-hold ts-rq-25-base ts-rq-25-enable ts-rq-25-hold ts-rq-30-base ts-rq-30-enable ts-rq-30-hold ts-rq-31-base ts-rq-31-enable ts-rq-31-hold ts-rq-32-base ts-rq-32-enable ts-rq-32-hold ts-rq-33-base ts-rq-33-enable ts-rq-33-hold)
  :in-theory (union-theories '(booleanp member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-rq-bounded-index
 (and (unsigned-byte-p 9 (logapp 1 parity (loghead 5 row)))
      (unsigned-byte-p 9 (logapp 1 parity (loghead 4 row))))
 :rule-classes nil))
(local (defthmd ts-rq-eligible-row
 (implies (unsigned-byte-p (ts-rq-width pc) row) (unsigned-byte-p 9 (ts-rq-index pc row)))
 :hints (("Goal" :use ((:instance ts-rq-bounded-index (parity (ts-rq-parity pc))))
  :in-theory (union-theories '(ts-rq-width ts-rq-index acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-rq-limit
 (implies (and (natp width) (unsigned-byte-p width (svex-eval form env)))
   (equal (svex-eval (s14-public-limit-term width form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-rq-pair-bits
 (implies (and (integerp row) (bitp parity)) (equal (4vec-concat 1 parity row) (logapp 1 parity row)))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p bitp)))))
(local (defthmd ts-rq-base-numeric
 (let ((row (svex-eval (ts-gain-row) env)))
 (implies (unsigned-byte-p (ts-rq-width pc) row)
   (equal (svex-eval (ts-rq-expected pc) env) (* 32 (ts-rq-index pc row)))))
 :hints (("Goal" :use ((:instance ts-sampler-row-base-numerical-value (row (ts-rq-index pc (svex-eval (ts-gain-row) env))))
    (:instance ts-rq-eligible-row (row (svex-eval (ts-gain-row) env))))
  :in-theory (union-theories '(ts-rq-expected ts-rq-index ts-rq-width ts-rq-parity ts-rq-pair-bits (:e bitp) ts-rq-limit ts-row-eval-constant-width-concat
   ts-row-eval-of-integer ts-rng-concat-on-integers acl2::unsigned-byte-p-forward (:e natp) (:e integerp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-both-planes-share-their-address-and-enable
 (implies (member-equal bank *ts-fr-banks*)
    (and (equal (ts-fr-enable bank t) (ts-fr-enable bank nil)) (equal (ts-fr-base bank t) (ts-fr-base bank nil))))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp)
       (:e ts-fr-enable) (:e ts-fr-base) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rq-ports
 (implies (and (booleanp high) (ts-rq-clock-p pc bank age row env) (member-equal age '(0 1)))
   (and (equal (svex-eval (ts-fr-enable bank high) env) (if (equal age 0) 1 0))
        (implies (equal age 0) (equal (svex-eval (ts-fr-base bank high) env) (* 32 row)))))
 :hints (("Goal" :use ((:instance ts-rq-guard-on (index row)) (:instance ts-rq-cones (address nil))
       (:instance ts-rq-cones (address t))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rq-guard pc age)) (rhs (ts-fr-enable bank nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rq-guard pc age)) (rhs (ts-fr-base bank nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rq-guard pc age)) (rhs (ts-rq-expected pc)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rq-guard pc age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rq-guard pc age)) (rhs 0)))
   :cases (high (equal age 0))
   :in-theory (union-theories '(ts-rq-clock-p ts-rq-both-planes-share-their-address-and-enable ts-rq-port ts-qd-selected ts-rq-base-numeric ts-rq-bank member-equal car-cons cdr-cons (:e member-equal) (:e car) (:e cdr) (:e consp)
       ts-row-eval-of-integer booleanp (:e booleanp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rq-bank-and-index
 (implies (ts-rq-clock-p pc bank age row env) (and (member-equal bank *ts-fr-banks*) (unsigned-byte-p 9 row)))
 :hints (("Goal" :use ((:instance ts-rq-eligible-row (row (svex-eval (ts-gain-row) env))))
  :in-theory (union-theories '(ts-rq-clock-p ts-rq-bank (:e member-equal)) (theory 'minimal-theory))))))
(defthmd ts-rq-a-qualified-read-loads-the-addressed-projection-plane
 (implies (and (booleanp high) (ts-rq-clock-p pc bank 0 row env))
  (equal (svex-eval (ts-fr-q bank high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-fr-ram bank high) env))))
 :hints (("Goal" :use (ts-fr-all-twelve-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-rq-ports (age 0))
       (:instance ts-row-word-ignores-upper-end-of-physical-plane (word (svex-eval (ts-fr-ram bank high) env)))
       (:instance ts-rq-bank-and-index (age 0)) ts-row-base-is-an-eligible-read-address
       (:instance ts-row-read-lanes-form-selected-slice (n 32) (bit 0) (base (ts-fr-base bank high)) (en (ts-fr-enable bank high))
                  (raw (ts-fr-framed bank high)) (q (ts-fr-q bank high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-rq-clock-p booleanp ts-fr-next ts-fr-lanes ts-fr-framed ts-row-eval-constant-width-concat
       ts-row-eval-of-integer svex-eval-of-quoted (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp fix
       acl2::unicity-of-0 acl2::commutativity-of-+ (:e integerp) (:e natp) (:e binary-+) (:e bitp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-rq-low-plane-hold
 (equal (4vec-concat 32 (4vec-part-select 0 32 word) 0) (4vec-concat 32 word 0))))
(defthmd ts-rq-a-qualified-hold-keeps-the-projection-output
 (implies (and (booleanp high) (ts-rq-clock-p pc bank 1 row env))
   (equal (svex-eval (ts-fr-q bank high t) env) (4vec-concat 32 (svex-eval (ts-fr-q bank high nil) env) 0)))
 :hints (("Goal" :use (ts-fr-all-twelve-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-rq-ports (age 1)) (:instance ts-rq-bank-and-index (age 1))
       (:instance ts-head-activation-disabled-lanes-hold-without-address (n 32) (bit 0) (base (ts-fr-base bank high))
           (en (ts-fr-enable bank high)) (raw (ts-fr-framed bank high)) (q (ts-fr-q bank high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-rq-clock-p booleanp ts-fr-next ts-fr-lanes ts-row-eval-constant-width-concat ts-row-eval-of-integer
         (:e integerp) (:e natp) (:e member-equal) (:e equal) ts-rq-low-plane-hold)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



(local (defthmd ts-rq-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-projection-ram-binding
 (implies (and (member-equal bank *ts-fr-banks*) (booleanp high)) (equal (svex-eval (ts-fr-ram bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-fr-path bank high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :use ((:instance ts-rq-old-register-lookup (path (ts-fr-path bank high "ram_MEM"))))
    :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) ts-fr-ram (:e ts-fr-path) (:e ts-head-weight-path-compatible-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-actual-clock-transports-register
  (implies (and (ts-qn-bits-p p) (ts-head-weight-path-compatible-p path))
   (equal (svex-eval (ts-add-reg path nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-add-reg path t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rq-old-register-lookup (p q) (prior (ts-row-state-after prior p)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name path) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-add-reg ts-row-state-after (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-projection-read-register-follows-the-clock
 (implies (and (member-equal bank *ts-fr-banks*) (booleanp high) (ts-qn-bits-p p))
   (equal (svex-eval (ts-fr-q bank high nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-fr-q bank high t) (ts-qn-env p prior))))
 :hints (("Goal" :cases (high) :use ((:instance ts-rq-actual-clock-transports-register (path (ts-fr-path bank high "bp_reg_sync"))))
    :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) ts-fr-q (:e ts-fr-path) (:e ts-head-weight-path-compatible-p) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-two-clocks-deliver-the-original-plane
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (member-equal bank *ts-fr-banks*) (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
       (ts-rq-clock-p pc bank 0 row read) (ts-rq-clock-p pc bank 1 row hold))
    (equal (svex-eval (ts-fr-q bank high nil) issue) (4vec-concat 32 (ts-fr-plane-word bank high row prior) 0))))
 :hints (("Goal" :use (
       ts-rq-projection-read-register-follows-the-clock
       (:instance ts-rq-projection-read-register-follows-the-clock (p q) (q r) (prior (ts-row-state-after prior p)))
       (:instance ts-rq-a-qualified-read-loads-the-addressed-projection-plane (env (ts-qn-env p prior)))
       (:instance ts-rq-a-qualified-hold-keeps-the-projection-output (env (ts-factor-rising-env p q prior))))
    :in-theory (union-theories '(ts-fr-plane-word ts-rq-projection-ram-binding ts-factor-rising-env)
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rq-routed-output-packs-the-two-read-planes
 (equal (svex-eval (ts-fr-output bank) env) (ts-addr-pack (svex-eval (ts-fr-q bank nil nil) env) (svex-eval (ts-fr-q bank t nil) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-fr-output ts-fr-q ts-add-reg ts-launch-word ts-addr-pack s14-public-limit-term
         ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-rq-pack-ignores-word-frames
 (equal (ts-addr-pack (4vec-concat 32 lo 0) (4vec-concat 32 hi 0)) (ts-addr-pack lo hi))))
(defthmd ts-rq-the-eight-rotary-reads-deliver-the-original-even-or-odd-projection-word
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-rq-clock-p pc bank 0 row read) (ts-rq-clock-p pc bank 1 row hold))
    (equal (svex-eval (ts-fr-output bank) issue) (ts-fr-word bank row prior))))
 :hints (("Goal" :use ((:instance ts-rq-bank-and-index (age 0) (env (ts-qn-env p prior))) (:instance ts-rq-two-clocks-deliver-the-original-plane (high t))
                          (:instance ts-rq-two-clocks-deliver-the-original-plane (high nil)))
    :in-theory (union-theories '(ts-rq-clock-p ts-fr-word ts-rq-routed-output-packs-the-two-read-planes ts-rq-pack-ignores-word-frames
      (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rq-both-operands-at-rotary-issue-come-from-the-original-read-clock
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p)))
        (address (ts-rtr-model-address pc (svex-eval (ts-launch-observe :position) read) (svex-eval (ts-gain-row) read))))
 (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-rq-clock-p pc bank 0 index read) (ts-rq-clock-p pc bank 1 index hold)
               (ts-rtr-clock-p pc 0 read) (ts-rtr-clock-p pc 1 hold))
   (and (equal (svex-eval (ts-fr-output bank) issue) (ts-fr-word bank index prior))
        (equal (logext 16 (svex-eval (ts-rtr-q nil) issue)) (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use ((:instance ts-rq-the-eight-rotary-reads-deliver-the-original-even-or-odd-projection-word (row index))
    (:instance ts-rtr-the-eight-rotary-instructions-fetch-the-original-signed-sine-or-cosine-and-hold-it-for-multiplication (age 0))
    (:instance ts-rtr-the-eight-rotary-instructions-fetch-the-original-signed-sine-or-cosine-and-hold-it-for-multiplication (age 1) (p q) (q r) (prior (ts-row-state-after prior p))))
    :in-theory (union-theories '(ts-factor-rising-env (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun ts-rp-sites (bank) (if (eq bank :q) '(22 23 24 25) '(30 31 32 33)))
(defun ts-rp-factor (bank a)
  (if a (svex-call 'signx (list 40 (ts-fr-output bank))) (svex-call 'signx (list 16 (ts-rtr-q nil)))))
(defun ts-rp-bits (bank high a)
 (let ((v (ts-rp-factor bank a)))
  (cond ((not a) (s14-public-limit-term 36 v))
        (high (s14-public-limit-term 27 (svex-call 'signx (list 21 (svex-call 'partsel (list 26 21 v))))))
        (t (s14-public-limit-term 26 v)))))
(defun ts-rp-enable (bank)
 (m5d-vg-all (list (ts-gm-clock (ts-rp-sites bank) 2) (ts-head-clock-sized 40 (ts-fr-output bank)) (ts-head-clock-sized 16 (ts-rtr-q nil)))))
(defun ts-rp-port (bank high a actual)
 (ts-qd-selected (ts-rp-enable bank) (if actual (ts-factor-dsp high a t) (ts-rp-bits bank high a))))
(ts-factor-compare (ts-rp-port :q nil nil t) (ts-rp-port :q nil nil nil) ts-rp-q-lo-b)
(ts-factor-compare (ts-rp-port :q nil t t) (ts-rp-port :q nil t nil) ts-rp-q-lo-a)
(ts-factor-compare (ts-rp-port :q t nil t) (ts-rp-port :q t nil nil) ts-rp-q-hi-b)
(ts-factor-compare (ts-rp-port :q t t t) (ts-rp-port :q t t nil) ts-rp-q-hi-a)
(ts-factor-compare (ts-rp-port :k nil nil t) (ts-rp-port :k nil nil nil) ts-rp-k-lo-b)
(ts-factor-compare (ts-rp-port :k nil t t) (ts-rp-port :k nil t nil) ts-rp-k-lo-a)
(ts-factor-compare (ts-rp-port :k t nil t) (ts-rp-port :k t nil nil) ts-rp-k-hi-b)
(ts-factor-compare (ts-rp-port :k t t t) (ts-rp-port :k t t nil) ts-rp-k-hi-a)

(local (defthmd ts-rp-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-rp-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-rp-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (fgl::def-fgl-thm ts-rp-sliced-high-keeps-its-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))

(local (defthmd ts-rp-cones
 (implies (and (member-equal bank '(:q :k)) (booleanp high) (booleanp a))
   (equal (svex-eval (ts-rp-port bank high a t) env) (svex-eval (ts-rp-port bank high a nil) env)))
 :hints (("Goal" :cases (high a) :use (ts-rp-q-hi-a ts-rp-q-lo-a ts-rp-q-hi-b ts-rp-q-lo-b
    ts-rp-k-hi-a ts-rp-k-lo-a ts-rp-k-hi-b ts-rp-k-lo-b)
    :in-theory (union-theories '(member-equal booleanp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rp-contact
 (implies (and (member-equal bank '(:q :k)) (booleanp high) (booleanp a) (equal (svex-eval (ts-rp-enable bank) env) 1))
    (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-rp-bits bank high a) env)))
 :hints (("Goal" :use (ts-rp-cones
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-rp-enable bank)) (rhs (ts-factor-dsp high a t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-rp-enable bank)) (rhs (ts-rp-bits bank high a))))
    :in-theory (union-theories '(ts-rp-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rp-issuing-the-rotary-sources-fills-both-physical-multipliers
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-rp-factor bank t) env)) (y (svex-eval (ts-rp-factor bank nil) env)))
 (implies (and (member-equal bank '(:q :k)) (ts-qn-bits-p p) (equal (svex-eval (ts-rp-enable bank) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next)))
 :hints (("Goal" :use ((:instance ts-rp-sliced-high-keeps-its-sign (x (svex-eval (ts-rp-factor bank t) (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-factor-latched-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock
         ts-rp-contact ts-rp-bits ts-rp-numeric-limit ts-rp-numeric-sign ts-rp-eval-slice
         acl2::logext-identity signed-byte-p integer-range-p (:t loghead) (:t logext) (:e booleanp) (:e posp) (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rp-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(defun ts-rp-values-p (bank env)
 (and (unsigned-byte-p 40 (svex-eval (ts-fr-output bank) env)) (unsigned-byte-p 16 (svex-eval (ts-rtr-q nil) env))))
(local (defthmd ts-rp-guard-is-true
 (implies (and (member-equal bank '(:q :k)) (member-equal pc (ts-rp-sites bank)) (ts-factor-clock-p pc 2 env) (ts-rp-values-p bank env))
    (equal (svex-eval (ts-rp-enable bank) env) 1))
 :hints (("Goal" :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-rp-sites bank)) (age 2)))
  :in-theory (union-theories '(ts-rp-sites ts-rp-enable ts-rp-values-p ts-product-clock-defined-size-makes-the-test-true
      m5d-vg-all ts-rp-eval-bitand ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e car) (:e cdr)
      (:e consp) (:e endp) (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-rp-extend-factors
 (and (signed-byte-p 33 (logext 16 y)) (equal (logext 33 (logext 16 y)) (logext 16 y))
      (equal (logext 47 (logext 40 x)) (logext 40 x))) :rule-classes nil))
(local (defthmd ts-rp-values
 (implies (ts-rp-values-p bank env)
 (and (equal (svex-eval (ts-rp-factor bank t) env) (logext 40 (svex-eval (ts-fr-output bank) env)))
      (equal (svex-eval (ts-rp-factor bank nil) env) (logext 16 (svex-eval (ts-rtr-q nil) env)))
      (signed-byte-p 33 (svex-eval (ts-rp-factor bank nil) env))))
 :hints (("Goal" :use ((:instance ts-rp-extend-factors (y (svex-eval (ts-rtr-q nil) env))))
  :in-theory (union-theories '(ts-rp-values-p ts-rp-factor ts-rp-numeric-sign acl2::unsigned-byte-p-forward (:e posp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rp-is-a-general-site
 (implies (member-equal pc (ts-rp-sites bank)) (member-equal pc *ts-gm-program-counters*))
 :hints (("Goal" :in-theory (enable ts-rp-sites member-equal)))))
(defthmd ts-rp-the-rotary-product-is-the-signed-projection-word-times-the-signed-rom-word
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-fr-output bank) env)) (y (svex-eval (ts-rtr-q nil) env)))
 (implies (and (member-equal bank '(:q :k)) (member-equal pc (ts-rp-sites bank)) (ts-qn-bits-p p)
               (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (ts-rp-values-p bank env))
  (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 40 x) (logext 16 y))))))
 :hints (("Goal" :use (ts-rp-issuing-the-rotary-sources-fills-both-physical-multipliers
      (:instance ts-rp-guard-is-true (env (ts-qn-env p prior)))
      (:instance ts-rp-values (env (ts-qn-env p prior))) ts-rp-is-a-general-site
      (:instance ts-rp-extend-factors (x (svex-eval (ts-fr-output bank) (ts-qn-env p prior))) (y (svex-eval (ts-rtr-q nil) (ts-qn-env p prior))))
      (:instance ts-gm-all-twenty-six-instructions-write-the-exact-signed-product (env (ts-factor-rising-env p q prior))
       (x (logext 40 (svex-eval (ts-fr-output bank) (ts-qn-env p prior)))) (y (logext 16 (svex-eval (ts-rtr-q nil) (ts-qn-env p prior))))))
    :in-theory (union-theories '((:t logext)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rp-rom-guard
 (implies (ts-rtr-clock-p pc age env) (equal (svex-eval (ts-rtr-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rtr-clock-p ts-rtr-guard ts-rq-cursor-value m5d-vg-all ts-rq-eval-bitand
       ts-product-clock-defined-size-makes-the-test-true ts-row-eval-of-integer member-equal car-cons cdr-cons endp
       (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rp-rom-cones
 (implies (and (member-equal pc *ts-rtr-sites*) (member-equal age '(0 1)))
    (equal (svex-eval (ts-rtr-port pc age t) env) (svex-eval (ts-rtr-port pc age nil) env)))
 :hints (("Goal" :use (ts-rtr-22-at-0 ts-rtr-22-at-1 ts-rtr-23-at-0 ts-rtr-23-at-1 ts-rtr-24-at-0 ts-rtr-24-at-1 ts-rtr-25-at-0 ts-rtr-25-at-1 ts-rtr-30-at-0 ts-rtr-30-at-1 ts-rtr-31-at-0 ts-rtr-31-at-1 ts-rtr-32-at-0 ts-rtr-32-at-1 ts-rtr-33-at-0 ts-rtr-33-at-1)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rp-rom-next
 (implies (ts-rtr-clock-p pc age env)
   (equal (svex-eval (ts-rtr-q t) env)
      (if (equal age 0) (svex-eval (ts-rtr-select pc) env) (svex-eval (ts-rtr-q nil) env))))
 :hints (("Goal" :use (ts-rp-rom-cones ts-rp-rom-guard
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-rtr-guard pc age)) (rhs (ts-rtr-q t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-rtr-guard pc age)) (rhs (if (equal age 0) (ts-rtr-select pc) (ts-rtr-q nil)))))
    :in-theory (union-theories '(ts-rtr-port ts-rtr-clock-p ts-qd-selected (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rp-rom-follow
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-rtr-q nil) (ts-qn-env q (ts-row-state-after prior p)))
                                   (svex-eval (ts-rtr-q t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 16) (path '("core" "rotary_rom" . "bp_reg_sync"))))
    :in-theory (union-theories '(ts-rtr-q ts-launch-word ts-add-reg ts-factor-rising-env (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local
 (defthmd ts-rp-packed-offset
   (implies (and (natp index) (integerp image))
     (equal (4vec-part-select (4vec-concat 4 0 index) 16 image)
            (loghead 16 (logtail (* 16 index) image))))
   :hints (("Goal"
     :in-theory (e/d (4vec-part-select 4vec-concat 4vec-zero-ext 4vec-rsh 4vec-shift-core
                      2vec-p 2vec->val 2vec 4vec->upper 4vec->lower
                      logapp bitops::ash-is-expt-*-x acl2::expt2)
                     (loghead logtail))
     :do-not-induct t))))

(local
 (defthmd ts-rp-rom-value
   (implies (and (integerp image) (natp (svex-eval address env)))
     (equal (svex-eval (svex-call 'partsel
                        (list (svex-call 'concat (list 4 0 address)) 16 (svex-quote image))) env)
            (loghead 16 (logtail (* 16 (svex-eval address env)) image))))
   :hints (("Goal"
     :use ((:instance ts-rp-packed-offset
              (index (svex-eval address env))))
     :in-theory (e/d (svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)
                     (4vec-part-select 4vec-concat loghead logtail))
     :do-not-induct t))))
(local (defthmd ts-rp-observed-index
 (let ((pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 10 row))
    (equal (svex-eval (ts-rtr-address pc) env) (ts-rtr-index pc pos row))))
 :hints (("Goal" :in-theory (union-theories '(ts-rtr-index ts-rtr-address ts-rng-concat-on-integers acl2::unsigned-byte-p-forward
       ts-row-eval-of-integer (:t logapp) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-rp-natural-index
 (and (natp (logapp 2 row (logapp 7 pos 0))) (natp (logapp 2 row (logapp 7 pos 1)))) :rule-classes nil))
(local (defthmd ts-rp-index-type
 (natp (ts-rtr-index pc pos row))
 :hints (("Goal" :use ts-rp-natural-index :in-theory (union-theories '(ts-rtr-index) (theory 'minimal-theory))))))
(local (defthmd ts-rp-selected-size
 (implies (ts-rtr-clock-p pc 0 env) (unsigned-byte-p 16 (svex-eval (ts-rtr-select pc) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-rtr-clock-p ts-rtr-select ts-rp-rom-value ts-rp-observed-index ts-rp-index-type
    bitops::unsigned-byte-p-of-loghead (:e posp) (:e nfix) (:e <) (:e car) (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rp-rom-read-clock
 (implies (and (ts-qn-bits-p p) (ts-rtr-clock-p pc 0 (ts-qn-env p prior)))
     (equal (svex-eval (ts-rtr-q nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-rtr-select pc) (ts-qn-env p prior))))
 :hints (("Goal" :use (ts-rp-rom-follow (:instance ts-rp-rom-next (env (ts-qn-env p prior)) (age 0)))
   :in-theory (union-theories '(ts-factor-rising-env (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rp-binary-coefficient
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)))
 (implies (and (ts-qn-bits-p p) (ts-rtr-clock-p pc 0 read)) (unsigned-byte-p 16 (svex-eval (ts-rtr-q nil) hold))))
 :hints (("Goal" :in-theory (union-theories '(ts-rp-rom-read-clock ts-rp-selected-size) (theory 'minimal-theory))))))
(local (defthmd ts-rp-binary-at-issue
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)) (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
 (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-rtr-clock-p pc 0 read) (ts-rtr-clock-p pc 1 hold))
     (unsigned-byte-p 16 (svex-eval (ts-rtr-q nil) issue))))
 :hints (("Goal" :use (ts-rp-binary-coefficient
    (:instance ts-rtr-the-eight-rotary-instructions-fetch-the-original-signed-sine-or-cosine-and-hold-it-for-multiplication
     (age 1) (p q) (q r) (prior (ts-row-state-after prior p))))
   :in-theory (union-theories '(ts-factor-rising-env (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rp-the-four-rotary-clocks-multiply-the-original-projection-and-original-model-coefficient
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)) (st (ts-pr-fetch-state p q prior))
        (issue (ts-qn-env r st)) (product (ts-factor-rising-env r s st))
        (address (ts-rtr-model-address pc (svex-eval (ts-launch-observe :position) read) (svex-eval (ts-gain-row) read))))
 (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-qn-bits-p r)
               (ts-rq-clock-p pc bank 0 index read) (ts-rq-clock-p pc bank 1 index hold)
               (ts-rtr-clock-p pc 0 read) (ts-rtr-clock-p pc 1 hold)
               (member-equal pc (ts-rp-sites bank)) (ts-factor-clock-p pc 2 issue) (ts-factor-clock-p pc 3 product)
               (unsigned-byte-p 40 (ts-fr-word bank index prior)))
   (equal (svex-eval (ts-norm-a "product" t) product)
          (loghead 64 (* (logext 40 (ts-fr-word bank index prior))
                         (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape))))))
 :hints (("Goal" :use (ts-rq-both-operands-at-rotary-issue-come-from-the-original-read-clock
   ts-rp-binary-at-issue (:instance ts-rq-bank-and-index (row index) (age 0) (env (ts-qn-env p prior)))
   (:instance ts-rp-the-rotary-product-is-the-signed-projection-word-times-the-signed-rom-word
     (p r) (q s) (prior (ts-pr-fetch-state p q prior))))
  :in-theory (union-theories '(ts-rp-values-p ts-rq-clock-p ts-rq-bank ts-factor-rising-env ts-pr-fetch-state (:e member-equal) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
