; Verify the embedding and residual X RAM writes, and follow both residual saturation instructions.
(in-package "SV")
(include-book "fitted-normalization-score-join" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Recover the 16-bit write port from the fitted bank and check its row decoder.
(defun ts-res-write-base ()
 (ts-head-activation-argument 0 (ts-head-activation-write-shift 8 (ts-sscan-write-payload))))
(defun ts-res-data () (ts-head-score-word-bits "head_score" 0 16))
(defun ts-res-expected ()
 (let* ((old (ts-x-storage nil)) (base (ts-res-write-base))
        (update (ts-head-activation-install-lanes 16 base (ts-res-data) old)))
  (svex-rewrite-top (svex-call 'concat (list 16384 (svex-call '?* (list (ts-sscan-enable) update old)) 0)))))
(defun ts-res-write-pair () (list (ts-x-storage t) (ts-res-expected)))
(defun ts-res-leaf-pairs ()
 (ts-row-form-leaves 50 (car (ts-res-write-pair)) (cadr (ts-res-write-pair))))
(local (defun ts-res-prove-memory (state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((leaves (ts-res-leaf-pairs))
      (- (cw "Checking the ~x0 physical X RAM write leaf pairs.~%" (len leaves)))
      (proofs (ts-row-form-leaf-certificates leaves)))
   (value
     `(defthmd ts-res-the-full-physical-x-bank-has-the-specified-write-equation
       (equal (svex-eval (ts-x-storage t) env) (svex-eval (ts-res-expected) env))
       :hints (("Goal" :use ((:instance ts-row-form-certificates-entail-edge-equivalence
              (fuel 50) (a (car (ts-res-write-pair))) (b (cadr (ts-res-write-pair))) (proofs ',proofs)))
        :in-theory (union-theories '(ts-res-write-pair car-cons cdr-cons
               (:e ts-res-leaf-pairs) (:e ts-row-form-leaf-certificates-ok) (:e ts-row-form-leaves)
               (:e ts-res-expected) (:e ts-x-storage) (:e equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))))))
(make-event (ts-res-prove-memory state))

(defun ts-res-store-guard (age) (m5d-vg-all (list (ts-gm-clock *ts-ret-x-writers* age) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-res-address (actual)
 (ts-qd-selected (ts-res-store-guard 7) (if actual (ts-res-write-base) (ts-x-address))))
(defun ts-res-clock-enable (age actual)
 (ts-qd-selected (ts-res-store-guard age) (if actual (ts-sscan-enable) (if (equal age 7) 1 0))))
(ts-factor-compare (ts-res-address t) (ts-res-address nil) ts-res-all-three-writers-select-the-current-row)
(ts-factor-compare (ts-res-clock-enable 0 t) (ts-res-clock-enable 0 nil) ts-res-x-write-enable-at-age-0)
(ts-factor-compare (ts-res-clock-enable 1 t) (ts-res-clock-enable 1 nil) ts-res-x-write-enable-at-age-1)
(ts-factor-compare (ts-res-clock-enable 2 t) (ts-res-clock-enable 2 nil) ts-res-x-write-enable-at-age-2)
(ts-factor-compare (ts-res-clock-enable 3 t) (ts-res-clock-enable 3 nil) ts-res-x-write-enable-at-age-3)
(ts-factor-compare (ts-res-clock-enable 4 t) (ts-res-clock-enable 4 nil) ts-res-x-write-enable-at-age-4)
(ts-factor-compare (ts-res-clock-enable 5 t) (ts-res-clock-enable 5 nil) ts-res-x-write-enable-at-age-5)
(ts-factor-compare (ts-res-clock-enable 6 t) (ts-res-clock-enable 6 nil) ts-res-x-write-enable-at-age-6)
(ts-factor-compare (ts-res-clock-enable 7 t) (ts-res-clock-enable 7 nil) ts-res-x-write-enable-at-age-7)


; Both residual sites consume the preceding 64-bit scalar.
(defun ts-rw-scalar-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age)
   (if (and (equal pc 58) (equal age 2)) (ts-head-clock-sized 48 (ts-rms-ss t nil)) 1)
   (ts-head-clock-sized (ts-norm-width (ts-norm-kind age)) (ts-norm-source (ts-norm-kind age))))))
(defun ts-rw-scalar (pc age actual)
 (ts-qd-selected (ts-rw-scalar-guard pc age) (ts-norm-output age actual)))
(ts-factor-compare (ts-rw-scalar 58 0 t) (ts-rw-scalar 58 0 nil) ts-rw-residual-58-scalar-at-age-0)
(ts-factor-compare (ts-rw-scalar 58 1 t) (ts-rw-scalar 58 1 nil) ts-rw-residual-58-scalar-at-age-1)
(ts-factor-compare (ts-rw-scalar 58 2 t) (ts-rw-scalar 58 2 nil) ts-rw-residual-58-scalar-at-age-2)
(ts-factor-compare (ts-rw-scalar 58 3 t) (ts-rw-scalar 58 3 nil) ts-rw-residual-58-scalar-at-age-3)
(ts-factor-compare (ts-rw-scalar 58 4 t) (ts-rw-scalar 58 4 nil) ts-rw-residual-58-scalar-at-age-4)
(ts-factor-compare (ts-rw-scalar 58 5 t) (ts-rw-scalar 58 5 nil) ts-rw-residual-58-scalar-at-age-5)
(ts-factor-compare (ts-rw-scalar 58 6 t) (ts-rw-scalar 58 6 nil) ts-rw-residual-58-scalar-at-age-6)
(ts-factor-compare (ts-rw-scalar 58 7 t) (ts-rw-scalar 58 7 nil) ts-rw-residual-58-scalar-at-age-7)
(ts-factor-compare (ts-rw-scalar 89 0 t) (ts-rw-scalar 89 0 nil) ts-rw-residual-89-scalar-at-age-0)
(ts-factor-compare (ts-rw-scalar 89 1 t) (ts-rw-scalar 89 1 nil) ts-rw-residual-89-scalar-at-age-1)
(ts-factor-compare (ts-rw-scalar 89 2 t) (ts-rw-scalar 89 2 nil) ts-rw-residual-89-scalar-at-age-2)
(ts-factor-compare (ts-rw-scalar 89 3 t) (ts-rw-scalar 89 3 nil) ts-rw-residual-89-scalar-at-age-3)
(ts-factor-compare (ts-rw-scalar 89 4 t) (ts-rw-scalar 89 4 nil) ts-rw-residual-89-scalar-at-age-4)
(ts-factor-compare (ts-rw-scalar 89 5 t) (ts-rw-scalar 89 5 nil) ts-rw-residual-89-scalar-at-age-5)
(ts-factor-compare (ts-rw-scalar 89 6 t) (ts-rw-scalar 89 6 nil) ts-rw-residual-89-scalar-at-age-6)
(ts-factor-compare (ts-rw-scalar 89 7 t) (ts-rw-scalar 89 7 nil) ts-rw-residual-89-scalar-at-age-7)

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-rw-part-bit
  (implies (and (unsigned-byte-p 6 col) (unsigned-byte-p 4 off))
     (equal (4vec-part-select off 1 (4vec-part-select (* 16 col) 16 word))
            (s14-scratch-vector-bit 16384 (+ (* 16 col) off) word)))
  :hints (("Goal" :in-theory
    (e/d (s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
          2vec-p 2vec->val 4vec-fix bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split
          bitops::logbitp-of-logtail unsigned-byte-p integer-range-p)
         (ash expt floor mod logbitp loghead logtail logapp)))
    (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-rw-word-limited
 (implies (unsigned-byte-p 6 row)
 (equal (4vec-concat 16 (4vec-part-select (* 16 row) 16 raw) 0) (4vec-part-select (* 16 row) 16 raw)))
 :hints (("Goal" :in-theory (e/d (unsigned-byte-p integer-range-p 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                             2vec-p 2vec->val bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                        (ash expt floor mod logbitp loghead logtail logapp)))
         (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-rw-store-limited
 (implies (unsigned-byte-p 16 data) (equal (4vec-concat 16 data 0) data))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p bitops::logapp-of-j-0)))))

(local (defthmd ts-rw-store-bus-bit
 (implies (and (unsigned-byte-p 6 column) (unsigned-byte-p 6 probe) (unsigned-byte-p 4 off)
               (equal (svex-eval base env) (* 16 column)))
  (equal (4vec-part-select off 1 (4vec-part-select (* 16 probe) 16
          (svex-eval (ts-head-activation-install-lanes 16 base (ts-head-activation-write-data) old) env)))
         (4vec-part-select off 1 (if (equal column probe) (svex-eval (ts-head-score-word-form "head_score" 16) env)
                                  (4vec-part-select (* 16 probe) 16 (svex-eval old env))))))
 :hints (("Goal" :use ((:instance ts-head-activation-install-alters-one-address (lanes (ts-head-activation-write-data)))
                       ts-norm-fit-write-lane-is-the-indexed-store-bit)
   :in-theory (union-theories '(ts-rw-part-bit) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-rw-a-fitted-sixteen-lane-write-replaces-only-the-addressed-activation-word
 (let ((new (4vec-part-select (* 16 probe) 16
                (svex-eval (ts-head-activation-install-lanes 16 base (ts-head-activation-write-data) old) env)))
       (desired (if (equal column probe) (svex-eval (ts-head-score-word-form "head_score" 16) env)
                                  (4vec-part-select (* 16 probe) 16 (svex-eval old env)))))
 (implies (and (unsigned-byte-p 6 column) (unsigned-byte-p 6 probe)
               (equal (svex-eval base env) (* 16 column))
               (implies (equal column probe) (unsigned-byte-p 16 (svex-eval (ts-head-score-word-form "head_score" 16) env))))
      (equal new desired)))
 :hints (("Goal" :use ((:instance ts-rw-store-bus-bit (off 0))
                     (:instance ts-rw-store-bus-bit (off 1))
                     (:instance ts-rw-store-bus-bit (off 2))
                     (:instance ts-rw-store-bus-bit (off 3))
                     (:instance ts-rw-store-bus-bit (off 4))
                     (:instance ts-rw-store-bus-bit (off 5))
                     (:instance ts-rw-store-bus-bit (off 6))
                     (:instance ts-rw-store-bus-bit (off 7))
                     (:instance ts-rw-store-bus-bit (off 8))
                     (:instance ts-rw-store-bus-bit (off 9))
                     (:instance ts-rw-store-bus-bit (off 10))
                     (:instance ts-rw-store-bus-bit (off 11))
                     (:instance ts-rw-store-bus-bit (off 12))
                     (:instance ts-rw-store-bus-bit (off 13))
                     (:instance ts-rw-store-bus-bit (off 14))
                     (:instance ts-rw-store-bus-bit (off 15))
           (:instance ts-norm-sixteen-slices-determine-the-normalization-word
             (a (4vec-part-select (* 16 probe) 16 (svex-eval (ts-head-activation-install-lanes 16 base (ts-head-activation-write-data) old) env)))
             (b (if (equal column probe) (svex-eval (ts-head-score-word-form "head_score" 16) env)
                      (4vec-part-select (* 16 probe) 16 (svex-eval old env))))))
  :in-theory (union-theories '(ts-rw-word-limited ts-rw-store-limited ts-norm-low-slices
    ts-probability-integer-address-concat-is-loghead ts-rng-concat-on-integers bitops::logapp-of-j-0 acl2::loghead-identity
    acl2::unsigned-byte-p-forward (:e integerp) (:e natp) (:e unsigned-byte-p) (:e consp) (:e equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rw-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-rw-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-rw-known-equality ts-rw-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-rw-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-rw-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-rw-known-equality m5d-vg-all ts-rw-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rw-six-bit-limit
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-rw-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-x-address) env) (* 16 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env))))
    :in-theory (union-theories '(ts-x-address ts-row-eval-constant-width-concat ts-rw-six-bit-limit ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-rw-clock-p (pc age row env)
 (and (member-equal pc *ts-ret-x-writers*) (ts-norm-age-p age) (ts-factor-clock-p pc age env)
      (unsigned-byte-p 6 row) (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-rw-port-guard-is-one
 (implies (ts-rw-clock-p pc age row env) (equal (svex-eval (ts-res-store-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rw-clock-p ts-res-store-guard ts-gm-clock ts-factor-clock-p
     ts-rw-sites-equality ts-rw-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-rw-eval-bitand
     ts-row-eval-of-integer ts-norm-age-p member-equal (:e integer-listp) (:e integerp) (:e 4vec-bitand)
     endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rw-enable-by-age
 (implies (ts-norm-age-p age)
    (equal (svex-eval (ts-res-clock-enable age t) env) (svex-eval (ts-res-clock-enable age nil) env)))
 :hints (("Goal" :use (ts-res-x-write-enable-at-age-0 ts-res-x-write-enable-at-age-1 ts-res-x-write-enable-at-age-2 ts-res-x-write-enable-at-age-3 ts-res-x-write-enable-at-age-4 ts-res-x-write-enable-at-age-5 ts-res-x-write-enable-at-age-6 ts-res-x-write-enable-at-age-7)
   :in-theory (union-theories '(ts-norm-age-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-rw-all-three-input-writers-have-the-right-strobe-and-address
 (implies (ts-rw-clock-p pc age row env)
  (and (equal (svex-eval (ts-sscan-enable) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-res-write-base) env) (* 16 row)))))
 :hints (("Goal" :use (ts-rw-port-guard-is-one ts-rw-enable-by-age ts-res-all-three-writers-select-the-current-row
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-res-store-guard age)) (rhs (ts-sscan-enable)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-res-store-guard age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-res-store-guard age)) (rhs 0))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-res-store-guard 7)) (rhs (ts-x-address)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-res-store-guard 7)) (rhs (ts-res-write-base))))
    :cases ((equal age 7))
    :in-theory (union-theories '(ts-rw-clock-p ts-res-address ts-res-clock-enable ts-qd-selected ts-rw-row-offset ts-row-eval-of-integer
      (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rw-old-memory
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rw-full-bank-update
 (let ((enabled (svex-eval (ts-sscan-enable) env)) (old (ts-x-storage nil)))
  (implies (bitp enabled)
    (equal (svex-eval (ts-x-storage t) env)
      (4vec-concat 16384
        (if (equal enabled 1) (svex-eval (ts-head-activation-install-lanes 16 (ts-res-write-base) (ts-head-activation-write-data) old) env)
            (svex-eval old env)) 0))))
 :hints (("Goal" :use ts-res-the-full-physical-x-bank-has-the-specified-write-equation
    :in-theory (union-theories '(ts-res-expected ts-res-data ts-head-activation-write-data svex-rewrite-top-correct
        ts-row-eval-constant-width-concat ts-row-eval-enabled-expression ts-row-eval-of-integer (:e natp)
        car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd ts-rw-the-embedding-and-both-residual-stores-update-exactly-one-x-cell
 (let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 16) env))
        (store (and (equal age 7) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (ts-rw-clock-p pc age row env)
                (implies store (unsigned-byte-p 16 data)))
      (equal (ts-x-word probe (ts-row-state-after prior p)) (if store data (ts-x-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-rw-all-three-input-writers-have-the-right-strobe-and-address (env (ts-qn-env p prior)))
       (:instance ts-rw-full-bank-update (env (ts-qn-env p prior)))
       (:instance ts-rw-a-fitted-sixteen-lane-write-replaces-only-the-addressed-activation-word (column row)
                (env (ts-qn-env p prior)) (base (ts-res-write-base)) (old (ts-x-storage nil)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name '("core" "x_mem_x_mem_0_0_s" . "ram_MEM"))
             (rst (car p)) (rx (cadr p)))
       (:instance ts-head-activation-column-ignores-framing (column probe)
              (word (svex-eval (ts-head-activation-install-lanes 16 (ts-res-write-base) (ts-head-activation-write-data) (ts-x-storage nil)) (ts-qn-env p prior))))
       (:instance ts-head-activation-column-ignores-framing (column probe) (word (svex-eval (ts-x-storage nil) (ts-qn-env p prior))))
       ts-rw-old-memory)
   :cases ((equal age 7))
   :in-theory (union-theories '(ts-rw-clock-p ts-qn-env ts-qn-bits-p ts-x-word ts-row-state-after ts-x-storage
             ts-head-activation-column-ignores-framing (:e bitp) car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Carry the fetched value through clipping and the physical store clock.
(defun ts-rw-site-p (pc) (member-equal pc '(58 89)))
(defun ts-rw-scalar-ready (pc age env)
 (and (ts-rw-site-p pc) (ts-norm-age-p age) (ts-factor-clock-p pc age env)
      (implies (and (equal pc 58) (equal age 2)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))))
(local (defthmd ts-rw-reached-operand-sets-the-scalar-guard
 (implies (and (ts-rw-scalar-ready pc age env) (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
   (equal (svex-eval (ts-rw-scalar-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rw-scalar-ready ts-rw-site-p ts-norm-age-p ts-rw-scalar-guard ts-norm-current
   ts-rw-cursor-value ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-rw-eval-bitand
   ts-norm-width ts-norm-kind member-equal endp ts-row-eval-of-integer car-cons cdr-cons (:e car) (:e cdr)
   (:e natp) (:e integerp) (:e 4vec-bitand) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rw-cones-at-both-residual-sites
 (implies (and (ts-rw-site-p pc) (ts-norm-age-p age))
    (equal (svex-eval (ts-rw-scalar pc age t) env) (svex-eval (ts-rw-scalar pc age nil) env)))
 :hints (("Goal" :use (ts-rw-residual-58-scalar-at-age-0
                  ts-rw-residual-58-scalar-at-age-1
                  ts-rw-residual-58-scalar-at-age-2
                  ts-rw-residual-58-scalar-at-age-3
                  ts-rw-residual-58-scalar-at-age-4
                  ts-rw-residual-58-scalar-at-age-5
                  ts-rw-residual-58-scalar-at-age-6
                  ts-rw-residual-58-scalar-at-age-7
                  ts-rw-residual-89-scalar-at-age-0
                  ts-rw-residual-89-scalar-at-age-1
                  ts-rw-residual-89-scalar-at-age-2
                  ts-rw-residual-89-scalar-at-age-3
                  ts-rw-residual-89-scalar-at-age-4
                  ts-rw-residual-89-scalar-at-age-5
                  ts-rw-residual-89-scalar-at-age-6
                  ts-rw-residual-89-scalar-at-age-7)
       :in-theory (union-theories '(ts-rw-site-p ts-norm-age-p member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rw-the-two-residual-instructions-implement-their-scalar-transfer
 (implies (and (ts-rw-scalar-ready pc age env) (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
    (equal (svex-eval (ts-norm-output age t) env) (svex-eval (ts-norm-output age nil) env)))
 :hints (("Goal" :use (ts-rw-reached-operand-sets-the-scalar-guard ts-rw-cones-at-both-residual-sites
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rw-scalar-guard pc age)) (rhs (ts-norm-output age t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rw-scalar-guard pc age)) (rhs (ts-norm-output age nil))))
    :in-theory (union-theories '(ts-rw-scalar-ready ts-rw-scalar ts-qd-selected) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rw-known-source-width
 (implies (and (ts-norm-age-p age) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age env) (ts-norm-expected age word)))
          (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-age-p ts-norm-expected ts-norm-kind ts-norm-width
              member-equal ts-norm-reference-is-sixteen-bits car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd ts-rw-fitted-clock-transports-the-residual-word
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-rw-scalar-ready pc age before) (unsigned-byte-p 64 word)
                 (equal (ts-norm-current age before) (ts-norm-expected age word)))
            (if (equal age 7)
                (equal (svex-eval (ts-head-score-word-form "head_score" 16) before) (ts-norm-reference-word word))
              (equal (ts-norm-current (1+ age) after) (ts-norm-expected (1+ age) word)))))
 :hints (("Goal" :use ((:instance ts-rw-known-source-width (env (ts-row-edge-env rst rx prior)))
                       (:instance ts-rw-the-two-residual-instructions-implement-their-scalar-transfer (env (ts-row-edge-env rst rx prior))))
          :in-theory (union-theories '(ts-norm-age-p ts-norm-expected ts-norm-current ts-norm-kind
                   ts-norm-output ts-norm-source ts-norm-sides ts-norm-a ts-norm-lane
                   ts-norm-clamped-word-is-the-reference-result ts-norm-observing-the-data-register-reads-the-preceding-write
                   member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



(defun ts-rw-window-p (n pc row pins prior)
 (if (zp n) t
   (let* ((i (1- n)) (env (ts-mp-env-at i pins prior)))
     (and (ts-qn-bits-p (nth i pins)) (ts-rw-clock-p pc i row env)
          (ts-rw-scalar-ready pc i env) (ts-rw-window-p i pc row pins prior)))))

(local (defun ts-rw-count (n) (if (zp n) 0 (1+ (ts-rw-count (1- n))))))
(local (defthmd ts-rw-age-range
 (implies (and (posp n) (<= n 7)) (and (natp (1- n)) (<= (1- n) 7) (not (equal (1- n) 7))
                                            (ts-norm-age-p (1- n)) (equal (+ 1 (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp ts-norm-age-p member-equal)))))
(local (defthmd ts-rw-index-arithmetic
 (implies (natp i) (and (equal (+ -1 1 i) i) (not (zp (1+ i))) (equal (+ 1 -1 i) i)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(local (defthmd ts-rw-one-indexed-edge
 (let* ((env (ts-mp-env-at i pins prior)) (after (ts-mp-state-at (1+ i) pins prior))
        (data (svex-eval (ts-head-score-word-form "head_score" 16) env)))
  (implies (and (natp i) (ts-rw-clock-p pc i row env) (ts-rw-scalar-ready pc i env)
                (ts-qn-bits-p (nth i pins)) (unsigned-byte-p 64 word) (unsigned-byte-p 6 probe)
                (equal (ts-norm-current i env) (ts-norm-expected i word)))
    (if (equal i 7)
       (and (equal data (ts-norm-reference-word word))
            (equal (ts-x-word probe after)
               (if (equal row probe) (ts-norm-reference-word word) (ts-x-word probe (ts-mp-state-at i pins prior)))))
       (and (equal (ts-norm-current (1+ i) (ts-mp-env-at (1+ i) pins prior)) (ts-norm-expected (1+ i) word))
            (equal (ts-x-word probe after) (ts-x-word probe (ts-mp-state-at i pins prior)))))))
 :hints (("Goal" :use ((:instance ts-rw-fitted-clock-transports-the-residual-word (age i)
           (prior (ts-mp-state-at i pins prior)) (rst (car (nth i pins))) (rx (cadr (nth i pins)))
           (next-rst (car (nth (1+ i) pins))) (next-rx (cadr (nth (1+ i) pins))))
       (:instance ts-rw-the-embedding-and-both-residual-stores-update-exactly-one-x-cell (age i)
            (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
    :expand ((ts-mp-state-at (1+ i) pins prior) (ts-mp-state-at 8 pins prior))
    :in-theory (union-theories '(ts-mp-env-at ts-qn-env ts-qn-bits-p ts-rw-clock-p ts-norm-reference-is-sixteen-bits
       ts-head-clock-state-after-uses-the-two-pin-bits ts-rw-index-arithmetic natp zp (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rw-the-first-seven-edges-propagate-the-word-and-retain-all-cells
 (implies (and (natp n) (<= n 7) (ts-rw-window-p n pc row pins prior)
        (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word)
        (equal (ts-norm-current 0 (ts-mp-env-at 0 pins prior)) word))
     (and (equal (ts-norm-current n (ts-mp-env-at n pins prior)) (ts-norm-expected n word))
          (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior))))
 :hints (("Goal" :induct (ts-rw-count n) :in-theory (union-theories '((:induction ts-rw-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-rw-age-range (:instance ts-rw-one-indexed-edge (i (1- n))))
      :expand ((ts-rw-window-p n pc row pins prior))
      :in-theory (union-theories '(ts-rw-index-arithmetic natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-norm-expected ts-mp-state-at natp zp (:e member-equal) (:e zp) (:e equal))
          (theory 'minimal-theory))))))
(defthmd ts-rw-both-residual-stores-write-the-saturated-original-scalar-and-preserve-the-other-63-cells
 (let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
  (implies (and (ts-rw-window-p 8 pc row pins prior) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word))
     (equal (ts-x-word probe (ts-mp-state-at 8 pins prior))
            (if (equal row probe) (ts-norm-reference-word word) (ts-x-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-rw-the-first-seven-edges-propagate-the-word-and-retain-all-cells
      (n 7) (word (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
      (:instance ts-rw-one-indexed-edge (i 7) (word (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior)))))
    :expand ((ts-rw-window-p 8 pc row pins prior))
    :in-theory (union-theories '(ts-norm-current ts-norm-kind ts-norm-source (:e ts-norm-kind)
             (:e member-equal) (:e natp) (:e <) (:e zp) (:e unary--) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
