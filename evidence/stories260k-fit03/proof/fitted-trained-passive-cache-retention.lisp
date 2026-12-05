; Idle and cancelled edges hold the fitted key/value cache used by the next request.
(in-package "SV")
(include-book "fitted-trained-accepted-step-operand-contacts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))

(defun ts-kpass-disabled-guard ()
 (svex-call 'bitor
   (list (m5d-vg-test '=== (ts-control-core-busy-form) 0)
         (m5d-vg-test '=== (ts-control-cancel-form) 1))))
(defun ts-kpass-enable (v b)
 (ts-qd-selected (ts-kpass-disabled-guard) (ts-kcell-enable v b)))
(defun ts-kpass-zero () 0)

(ts-factor-compare (ts-kpass-enable nil 0) (ts-kpass-zero) ts-kpass-the-passive-key-bank-zero-does-not-write)
(ts-factor-compare (ts-kpass-enable nil 1) (ts-kpass-zero) ts-kpass-the-passive-key-bank-one-does-not-write)
(ts-factor-compare (ts-kpass-enable t 0) (ts-kpass-zero) ts-kpass-the-passive-value-bank-zero-does-not-write)
(ts-factor-compare (ts-kpass-enable t 1) (ts-kpass-zero) ts-kpass-the-passive-value-bank-one-does-not-write)

(defun ts-kpass-edge-p (env)
 (or (equal (svex-eval (ts-control-core-busy-form) env) 0)
     (equal (svex-eval (ts-control-cancel-form) env) 1)))

(local (defthmd ts-kpass-the-passive-edge-activates-the-miter-guard
 (implies (ts-kpass-edge-p env) (equal (svex-eval (ts-kpass-disabled-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-kpass-disabled-guard ts-kpass-edge-p
       ts-kpage-known-equality ts-kpage-eval-bitor ts-row-eval-of-integer
       (:e 4vec-bitor) (:e equal) (:e integerp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpass-the-checked-passive-edge-disables-all-four-ports
 (implies (and (booleanp v) (bitp b) (ts-kpass-edge-p env))
     (equal (svex-eval (ts-kcell-enable v b) env) 0))
 :hints (("Goal" :use (ts-kpass-the-passive-key-bank-zero-does-not-write
       ts-kpass-the-passive-key-bank-one-does-not-write ts-kpass-the-passive-value-bank-zero-does-not-write
       ts-kpass-the-passive-value-bank-one-does-not-write
       ts-kpass-the-passive-edge-activates-the-miter-guard)
    :cases (v (equal b 0))
    :in-theory (union-theories '(ts-kpass-enable ts-kpass-zero ts-kpage-select-true ts-row-eval-of-integer
       booleanp bitp (:e 4vec-bitor) (:e equal) (:e integerp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpage-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-kpage-names-ok (v b n)
 (if (zp n) t (and (ts-head-weight-path-compatible-p (ts-kcell-path v b (1- n) "ram_MEM")) (ts-kpage-names-ok v b (1- n))))))
(local (defthmd ts-kpage-name-below
 (implies (and (natp p) (natp n) (< p n) (ts-kpage-names-ok v b n))
   (ts-head-weight-path-compatible-p (ts-kcell-path v b p "ram_MEM")))
 :hints (("Goal" :induct (ts-kpage-names-ok v b n) :in-theory (e/d (ts-kpage-names-ok) (ts-kcell-path ts-head-weight-path-compatible-p))))))
(local (defthmd ts-kpage-path-compatible
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16)) (ts-head-weight-path-compatible-p (ts-kcell-path v b p "ram_MEM")))
 :hints (("Goal" :use ((:instance ts-kpage-name-below (n 16))) :cases ((equal v t) (equal b 0))
       :in-theory (union-theories '(booleanp bitp (:e natp) (:e ts-kpage-names-ok) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpage-before
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16))
 (equal (svex-eval (ts-kcell-ram v b p nil) (ts-qn-env pin prior)) (ts-kcell-word v b p prior)))
 :hints (("Goal" :use (ts-kpage-path-compatible (:instance ts-kpage-old-register-lookup (p pin) (path (ts-kcell-path v b p "ram_MEM"))))
      :in-theory (union-theories '(ts-kcell-ram ts-kcell-word) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kpage-after
 (implies (ts-qn-bits-p pin)
 (equal (ts-kcell-word v b p (ts-row-state-after prior pin)) (svex-eval (ts-kcell-ram v b p t) (ts-qn-env pin prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-kcell-path v b p "ram_MEM"))
      (rst (car pin)) (rx (cadr pin))))
   :in-theory (union-theories '(ts-kcell-word ts-row-state-after ts-kcell-ram ts-add-reg ts-qn-bits-p ts-qn-env (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpage-framed-probe
 (implies (unsigned-byte-p 14 probe)
     (equal (4vec-part-select probe 1 (4vec-concat 16384 word 0)) (4vec-part-select probe 1 word)))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
             2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
           (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-kpass-a-passive-edge-holds-every-cache-bit
 (implies (and (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior))
               (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin)) (ts-kcell-bit v b p probe prior)))
 :hints (("Goal" :use ((:instance ts-kpass-the-checked-passive-edge-disables-all-four-ports (env (ts-qn-env pin prior)))
       (:instance ts-kcell-the-next-cache-plane-is-the-one-bit-write-at-the-common-address (env (ts-qn-env pin prior))))
   :in-theory (union-theories '(ts-kcell-bit ts-kpage-before ts-kpage-after ts-kpage-framed-probe (:e equal) (:e bitp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-kpass-count (n) (if (zp n) 0 (1+ (ts-kpass-count (1- n))))))

(local (defthmd ts-kpass-the-cache-word-assembled-from-passive-bits-is-unchanged
 (implies (and (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior)) (booleanp v)
               (bitp b) (natp count) (<= count 16) (unsigned-byte-p 14 addr))
   (equal (ts-kbus-source v b addr count (ts-row-state-after prior pin)) (ts-kbus-source v b addr count prior)))
 :hints (("Goal" :induct (ts-kpass-count count)
   :in-theory (union-theories '((:induction ts-kpass-count) ts-kbus-source natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-kpass-a-passive-edge-holds-every-cache-bit (p (1- count)) (probe addr)))
    :in-theory (union-theories '(ts-kbus-source natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpage-bank-binary (bitp (ts-krd-bank ell)) :hints (("Goal" :in-theory (enable ts-krd-bank bitp)))))

(defthmd ts-kpass-a-passive-fitted-edge-preserves-every-cache-word
 (implies (and (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior)) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-row-state-after prior pin))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kpass-the-cache-word-assembled-from-passive-bits-is-unchanged
      (count 16) (b (ts-krd-bank ell)) (addr (ts-kport-index ell col (ts-krd-row head inner)))))
  :in-theory (union-theories '(ts-kbus-original ts-kpage-bank-binary ts-kport-index unsigned-byte-p-of-logapp unsigned-byte-p-of-loghead
    (:e natp) (:e <) (:e integerp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kpass-a-passive-fitted-edge-retains-the-computed-cache-prefix
 (implies (and (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior))
               (ts-kframe-cache-prefix-agrees-p cached 0 prior ram tape))
    (ts-kframe-cache-prefix-agrees-p cached 0 (ts-row-state-after prior pin) ram tape))
 :hints (("Goal" :use ((:instance ts-kframe-cache-prefix-agrees-p-necc (pos cached) (progressed 0)
  (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness cached 0 (ts-row-state-after prior pin) ram tape)))
  (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness cached 0 (ts-row-state-after prior pin) ram tape)))
  (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness cached 0 (ts-row-state-after prior pin) ram tape)))
  (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness cached 0 (ts-row-state-after prior pin) ram tape)))
  (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness cached 0 (ts-row-state-after prior pin) ram tape)))))
  :expand ((ts-kframe-cache-prefix-agrees-p cached 0 (ts-row-state-after prior pin) ram tape))
  :in-theory (union-theories '(ts-kpass-a-passive-fitted-edge-preserves-every-cache-word) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kpass-cache-agreement-with-identical-ram-permits-a-tape-extension
 (implies (ts-kframe-cache-prefix-agrees-p cached 0 prior ram tape)
   (ts-kframe-cache-prefix-agrees-p cached 0 prior ram (append tape suffix)))
 :hints (("Goal" :use ((:instance ts-kframe-cache-prefix-agrees-p-necc (pos cached) (progressed 0)
  (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))
  (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness cached 0 prior ram (append tape suffix))))))
  :expand ((ts-kframe-cache-prefix-agrees-p cached 0 prior ram (append tape suffix)))
  :in-theory (union-theories '(ts-latt-model-cache acl2::tp-read car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kpass-a-passive-append-preserves-the-fresh-reference-cache-prefix
 (let* ((out (ts-row-state-after prior pin)) (newtape (append tape (list word))))
 (implies (and (natp cached) (<= cached (len tape)) (ts-qn-bits-p pin) (ts-kpass-edge-p (ts-qn-env pin prior))
               (ts-kframe-cache-prefix-agrees-p cached 0 prior (ts-lpos-model-prefix cached 0 nil tape) tape))
    (ts-kframe-cache-prefix-agrees-p cached 0 out (ts-lpos-model-prefix cached 0 nil newtape) newtape)))
 :hints (("Goal" :use (
   (:instance ts-lpos-extending-the-tape-preserves-every-executable-prefix-computed-before-the-extension
        (n cached) (pos 0) (ram nil) (suffix (list word)))
   (:instance ts-kpass-a-passive-fitted-edge-retains-the-computed-cache-prefix
        (ram (ts-lpos-model-prefix cached 0 nil tape)))
   (:instance ts-kpass-cache-agreement-with-identical-ram-permits-a-tape-extension
        (prior (ts-row-state-after prior pin)) (ram (ts-lpos-model-prefix cached 0 nil tape)) (suffix (list word))))
  :in-theory (union-theories '(acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number natp
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
