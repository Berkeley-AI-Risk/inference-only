; Prove addressed token writes from the fitted Gowin tape-memory lane structure.
(in-package "SV")
(include-book "fitted-trained-accepted-step-exact-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-lpos-tape-write-address-term ()
 (ts-head-activation-argument 0 (ts-lpos-tape-actual-branch)))

(local (defthmd ts-lpos-tape-memory-has-the-fitted-write-mux
 (equal (ts-lpos-tape-memory-form t) (ts-lpos-tape-write-shape))
 :hints (("Goal" :in-theory (union-theories '((:e ts-lpos-tape-memory-form) (:e ts-lpos-tape-write-shape)) (theory 'minimal-theory))))))


(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))


(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))


(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))


(local (defthmd ts-kpage-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defun ts-lpos-tape-write-on-guard ()
 (m5d-vg-test '=== (ts-lpos-tape-write-contact) 1))
(defun ts-tape-selected-physical-enable-form (actual)
 (ts-qd-selected (ts-lpos-tape-write-on-guard)
   (if actual (ts-lpos-tape-actual-enable) 1)))
(ts-factor-compare (ts-tape-selected-physical-enable-form t) (ts-tape-selected-physical-enable-form nil)
                   ts-tape-the-asserted-contact-switches-the-native-memory-mux)

(defun ts-lpos-tape-write-index-guard ()
 (m5d-vg-all (list (ts-lpos-tape-write-on-guard)
   (ts-head-clock-sized 8 (ts-launch-word 8 "length" nil)))))
(defun ts-lpos-tape-write-index-form (actual)
 (ts-qd-selected (ts-lpos-tape-write-index-guard)
   (if actual (ts-lpos-tape-write-address-term)
       (svex-call '* (list (ts-launch-word 8 "length" nil) 9)))))
(ts-factor-compare (ts-lpos-tape-write-index-form t) (ts-lpos-tape-write-index-form nil)
                   ts-lpos-the-asserted-tape-contact-writes-at-the-current-length)

(defun ts-tape-write-lane-form (i)
 (if (zp i) (ts-lpos-tape-actual-branch)
   (ts-head-activation-argument 2 (ts-tape-write-lane-form (1- i)))))
(defun ts-tape-write-lane-source-forms (i n)
 (if (zp n) nil
   (cons (ts-head-activation-argument 3 (ts-tape-write-lane-form i))
         (ts-tape-write-lane-source-forms (1+ i) (1- n)))))
(defun ts-tape-enabled-payload-form (actual)
 (ts-qd-selected (ts-lpos-tape-write-on-guard)
   (if actual (ts-row-pack-bits (ts-tape-write-lane-source-forms 0 9))
       (ts-cdf-tape-payload))))
(ts-factor-compare (ts-tape-enabled-payload-form t) (ts-tape-enabled-payload-form nil)
                   ts-tape-the-nine-write-lanes-carry-the-observed-payload)

(local (defthmd ts-tape-contiguous-native-installs-combine
 (implies (and (natp addr) (natp width))
   (equal (4vec-part-install addr 1 (4vec-part-install (+ 1 addr) width old hi) lo)
          (4vec-part-install addr (+ 1 width) old (4vec-concat 1 lo hi))))
 :hints (("Goal" :in-theory
    (e/d (4vec-part-install 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
          2vec-p 2vec->val 2vec natp bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
         (ash expt floor mod logbitp loghead logtail logapp)))
   (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-tape-empty-native-install-holds-the-old-word
 (implies (natp addr)
   (equal (4vec-part-install addr 0 old data) (4vec-fix old)))
 :hints (("Goal" :in-theory
    (e/d (4vec-part-install 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
          2vec-p 2vec->val 2vec natp bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
         (ash expt floor mod logbitp loghead logtail logapp)))
   (acl2::logbitp-reasoning :prune-examples nil))))

(defun ts-tape-native-write-chain (i base inputs old)
 (if (endp inputs) old
   (svex-call 'partinst
       (list (ts-row-bit-address base i) 1
            (ts-tape-native-write-chain (1+ i) base (cdr inputs) old) (car inputs)))))

(local (defthmd ts-tape-update-is-the-native-gowin-lane-chain
 (equal (ts-lpos-tape-actual-branch)
     (ts-tape-native-write-chain 0 (ts-lpos-tape-write-address-term)
                   (ts-tape-write-lane-source-forms 0 9) (ts-lpos-tape-memory-form nil)))
 :hints (("Goal" :in-theory (union-theories '((:e ts-lpos-tape-actual-branch) (:e ts-tape-native-write-chain)
       (:e ts-lpos-tape-write-address-term) (:e ts-tape-write-lane-source-forms) (:e ts-lpos-tape-memory-form))
       (theory 'minimal-theory))))))

(local (defthmd ts-tape-eval-install
 (equal (svex-eval (svex-call 'partinst (list addr 1 old data)) env)
   (4vec-part-install (svex-eval addr env) 1 (svex-eval old env) (svex-eval data env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply ts-row-eval-of-integer) (4vec-part-install))))))

(local (defthmd ts-tape-eval-one-address
 (implies (and (natp (svex-eval base env)) (natp i) (< (+ i (svex-eval base env)) (expt 2 32)))
   (equal (svex-eval (ts-row-bit-address base i) env) (+ i (svex-eval base env))))
 :hints (("Goal" :use ((:instance ts-row-install-index-agrees-with-native-index (offset i)))
     :in-theory (e/d (s14-scratch-address-plus-offset
                       4vec-concat 4vec-plus 4vec 2vec-p 2vec->val 2vec
                       acl2::loghead-identity unsigned-byte-p integer-range-p natp zp)
                     (ts-row-bit-address))))))

(local (defthmd ts-tape-the-lane-chain-installs-the-packed-word
 (implies (and (natp (svex-eval base env)) (natp i)
                (<= (+ i (len inputs) (svex-eval base env)) (expt 2 32)))
   (equal (svex-eval (ts-tape-native-write-chain i base inputs old) env)
     (4vec-part-install (+ i (svex-eval base env)) (len inputs)
          (svex-eval old env) (svex-eval (ts-row-pack-bits inputs) env))))
 :hints (("Goal" :induct (ts-tape-native-write-chain i base inputs old)
     :in-theory (union-theories '((:induction ts-tape-native-write-chain) ts-tape-native-write-chain
       ts-tape-eval-install ts-row-pack-bits ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-tape-empty-native-install-holds-the-old-word ts-tape-contiguous-native-installs-combine
       ts-tape-eval-one-address 4vec-fix-of-4vec return-type-of-svex-eval.val (:type-prescription svex-eval)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0
       len natp endp (:e natp) (:e expt) (:e consp) (:e equal) (:e <) (:e zp)
       (:type-prescription len) (:e binary-+) (:e cdr) (:e car) (:e len)) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-tape-eval-one-address
      (:instance ts-tape-contiguous-native-installs-combine
         (addr (+ i (svex-eval base env))) (width (len (cdr inputs)))
         (hi (svex-eval (ts-row-pack-bits (cdr inputs)) env))
         (lo (svex-eval (car inputs) env)) (old (svex-eval old env))))))))

(local (defthmd ts-tape-slot-ignores-unreachable-high-memory
 (implies (unsigned-byte-p 8 pos)
  (equal (4vec-part-select (* 9 pos) 9 (4vec-concat 18432 word high))
         (4vec-part-select (* 9 pos) 9 word)))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
        2vec-p 2vec->val 2vec bitops::logbitp-of-logapp-split unsigned-byte-p integer-range-p
        bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
     (ash expt floor mod logbitp loghead logtail logapp)))
   (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-tape-nine-bit-writing-overwrites-only-the-selected-word
 (implies (and (natp slot) (natp pos))
   (equal (4vec-part-select (* 9 pos) 9 (4vec-part-install (* 9 slot) 9 mem word))
     (if (equal slot pos) (4vec-part-select 0 9 word) (4vec-part-select (* 9 pos) 9 mem))))
 :hints (("Goal" :cases ((equal slot pos) (< slot pos))
    :in-theory (e/d (4vec-part-select 4vec-part-install 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
        2vec-p 2vec->val 2vec bitops::logbitp-of-logapp-split natp
        bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
     (ash expt floor mod logbitp loghead logtail logapp)))
   (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-tape-the-numeric-payload-needs-no-truncation
 (implies (unsigned-byte-p 9 word)
    (equal (4vec-part-select 0 9 word) word))
 :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                4vec-concat 2vec-p 2vec->val 2vec acl2::loghead-identity unsigned-byte-p integer-range-p)))))

(local (defthmd ts-tape-selected-actual-mux-is-on
 (implies (equal (svex-eval (ts-lpos-tape-write-contact) env) 1)
   (equal (svex-eval (ts-lpos-tape-actual-enable) env) 1))
 :hints (("Goal" :use (ts-tape-the-asserted-contact-switches-the-native-memory-mux)
   :in-theory (union-theories '(ts-tape-selected-physical-enable-form ts-lpos-tape-write-on-guard
     ts-kpage-known-equality ts-kpage-select-true ts-row-eval-of-integer (:e integerp) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-bounded-write-selects-the-index-miter
 (implies (and (equal (svex-eval (ts-lpos-tape-write-contact) env) 1)
               (unsigned-byte-p 8 (svex-eval (ts-launch-word 8 "length" nil) env)))
    (equal (svex-eval (ts-lpos-tape-write-index-guard) env) 1))
 :hints (("Goal" :use ((:instance ts-parser-sizing-test-reports-the-actual-field-width
                         (w 8) (term (ts-launch-word 8 "length" nil))))
  :in-theory (union-theories '(ts-lpos-tape-write-index-guard ts-lpos-tape-write-on-guard ts-kpage-known-equality
       ts-kpage-eval-bitand ts-row-eval-of-integer m5d-vg-all car-cons cdr-cons endp member-equal
       (:e endp) (:e car) (:e cdr) (:e consp) (:e 4vec-bitand) (:e integerp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-eval-nine-times-length
 (implies (integerp (svex-eval form env))
  (equal (svex-eval (svex-call '* (list form 9)) env) (* 9 (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-times 4vec-p-when-integerp)))))

(local (defthmd ts-tape-selected-physical-base-is-nine-times-length
 (let ((slot (svex-eval (ts-launch-word 8 "length" nil) env)))
 (implies (and (equal (svex-eval (ts-lpos-tape-write-contact) env) 1) (unsigned-byte-p 8 slot))
  (equal (svex-eval (ts-lpos-tape-write-address-term) env) (* 9 slot))))
 :hints (("Goal" :use (ts-lpos-the-asserted-tape-contact-writes-at-the-current-length
       ts-tape-the-bounded-write-selects-the-index-miter)
  :in-theory (union-theories '(ts-lpos-tape-write-index-form ts-kpage-select-true
      ts-tape-eval-nine-times-length unsigned-byte-p integer-range-p
      (:e expt) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-write-form-supplies-the-observed-payload
 (implies (equal (svex-eval (ts-lpos-tape-write-contact) env) 1)
    (equal (svex-eval (ts-row-pack-bits (ts-tape-write-lane-source-forms 0 9)) env)
          (svex-eval (ts-cdf-tape-payload) env)))
 :hints (("Goal" :use (ts-tape-the-nine-write-lanes-carry-the-observed-payload)
  :in-theory (union-theories '(ts-tape-enabled-payload-form ts-lpos-tape-write-on-guard
      ts-kpage-known-equality ts-kpage-select-true ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-native-memory-stores-the-nine-bit-payload
 (let ((slot (svex-eval (ts-launch-word 8 "length" nil) env)))
 (implies (and (equal (svex-eval (ts-lpos-tape-write-contact) env) 1) (unsigned-byte-p 8 slot))
   (equal (svex-eval (ts-lpos-tape-memory-form t) env)
       (4vec-concat 18432 (4vec-part-install (* 9 slot) 9
               (svex-eval (ts-lpos-tape-memory-form nil) env) (svex-eval (ts-cdf-tape-payload) env)) 0))))
 :hints (("Goal" :use (
   ts-lpos-tape-memory-has-the-fitted-write-mux ts-tape-selected-actual-mux-is-on
   ts-tape-selected-physical-base-is-nine-times-length ts-tape-the-write-form-supplies-the-observed-payload
   (:instance ts-row-eval-enabled-expression (en (ts-lpos-tape-actual-enable))
       (then (ts-lpos-tape-actual-branch)) (else (ts-lpos-tape-memory-form nil)))
   (:instance ts-tape-the-lane-chain-installs-the-packed-word
        (i 0) (base (ts-lpos-tape-write-address-term)) (inputs (ts-tape-write-lane-source-forms 0 9))
        (old (ts-lpos-tape-memory-form nil))))
  :in-theory (union-theories '(ts-lpos-tape-write-shape ts-tape-update-is-the-native-gowin-lane-chain
      ts-row-eval-constant-width-concat ts-row-eval-of-integer
      unsigned-byte-p integer-range-p natp acl2::unicity-of-0 fix-of-number
      (:e len) (:e ts-tape-write-lane-source-forms) (:e natp) (:e bitp) (:e integerp) (:e equal) (:e expt))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-observed-storage-register-installs-the-payload
 (let* ((env (ts-qn-env pin prior)) (slot (svex-eval (ts-launch-word 8 "length" nil) env))
        (key (s14-public-register-key '("tape_ram" . "ram_MEM")))
        (word (svex-eval (ts-cdf-tape-payload) env)))
  (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 8 slot)
                (equal (svex-eval (ts-lpos-tape-write-contact) env) 1))
   (equal (svex-env-lookup key (ts-row-state-after prior pin))
       (4vec-concat 18432 (4vec-part-install (* 9 slot) 9 (svex-env-lookup key prior) word) 0))))
 :hints (("Goal" :use (
    (:instance ts-row-state-form-denotes-actual-observed-clock (name '("tape_ram" . "ram_MEM"))
       (rst (car pin)) (rx (cadr pin)))
    (:instance ts-kpage-old-register-lookup (p pin) (path '("tape_ram" . "ram_MEM")))
    (:instance ts-tape-native-memory-stores-the-nine-bit-payload (env (ts-qn-env pin prior))))
  :in-theory (union-theories '(ts-lpos-tape-memory-form ts-add-reg ts-qn-env ts-qn-bits-p ts-row-state-after
         ts-head-clock-state-after-uses-the-two-pin-bits (:e ts-head-weight-path-compatible-p) (:e equal))
       (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-an-enabled-fitted-store-updates-only-the-current-tape-length
 (let* ((env (ts-qn-env pin prior)) (slot (svex-eval (ts-launch-word 8 "length" nil) env))
        (word (svex-eval (ts-cdf-tape-payload) env)))
 (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 8 slot) (unsigned-byte-p 8 pos)
               (unsigned-byte-p 9 word) (equal (svex-eval (ts-lpos-tape-write-contact) env) 1))
   (equal (ts-ti-word pos (ts-row-state-after prior pin))
      (if (equal pos slot) word (ts-ti-word pos prior)))))
 :hints (("Goal" :use (
    (:instance ts-tape-nine-bit-writing-overwrites-only-the-selected-word
        (slot (svex-eval (ts-launch-word 8 "length" nil) (ts-qn-env pin prior)))
        (mem (svex-env-lookup (s14-public-register-key '("tape_ram" . "ram_MEM")) prior))
        (word (svex-eval (ts-cdf-tape-payload) (ts-qn-env pin prior)))))
  :in-theory (union-theories '(ts-ti-word ts-tape-observed-storage-register-installs-the-payload
        ts-tape-the-numeric-payload-needs-no-truncation ts-tape-slot-ignores-unreachable-high-memory
        unsigned-byte-p integer-range-p natp (:e expt) acl2::commutativity-of-* (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
