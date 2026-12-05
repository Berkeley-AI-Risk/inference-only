; Track writes to the trained feed-forward gate and up memories, including
; the gate cell consumed by the temperature-one design's last projection.
(in-package "SV")
(include-book "fitted-projection-to-sampled-token" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-gw-path (gatep high)
 (ts-mw-path (if gatep "gate" "up") high "ram_MEM"))
(defun ts-gw-raw (gatep high next) (ts-add-reg (ts-gw-path gatep high) next))
(defun ts-gw-selector (gatep high) (ts-head-activation-argument 1 (ts-gw-raw gatep high t)))
(defun ts-gw-enable (gatep high) (ts-head-activation-argument 0 (ts-gw-selector gatep high)))
(defun ts-gw-base (gatep high) (ts-head-activation-argument 0
     (ts-head-activation-write-shift 24 (ts-head-activation-argument 1 (ts-gw-selector gatep high)))))
(defun ts-gw-expected (gatep high)
 (let* ((old (ts-gw-raw gatep high nil))
        (updated (ts-row-install-lanes 32 (ts-gw-base gatep high) (ts-ow-data high) old)))
   (svex-rewrite-top (svex-call 'concat (list 16384 (svex-call '?* (list (ts-gw-enable gatep high) updated old)) 0)))))
(defun ts-gw-pair (gatep high) (list (ts-gw-raw gatep high t) (ts-gw-expected gatep high)))
(local (defun ts-gw-prove-port (gatep high name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((pair (ts-gw-pair gatep high)) (leaves (ts-row-form-leaves 50 (car pair) (cadr pair)))
      (- (cw "Comparing ~x0 write leaves for gate=~x1, upper plane=~x2.~%" (len leaves) gatep high))
      (proofs (ts-row-form-leaf-certificates leaves)))
 (value `(defthmd ,name
   (equal (svex-eval (car (ts-gw-pair ,gatep ,high)) env) (svex-eval (cadr (ts-gw-pair ,gatep ,high)) env))
   :hints (("Goal" :use ((:instance ts-row-form-certificates-entail-edge-equivalence (fuel 50)
       (a (car (ts-gw-pair ,gatep ,high))) (b (cadr (ts-gw-pair ,gatep ,high))) (proofs ',proofs)))
      :in-theory (union-theories '((:e ts-gw-pair) (:e car) (:e cdr) (:e ts-row-form-leaf-certificates-ok)
         (:e ts-row-form-leaves)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))))
(make-event (ts-gw-prove-port t nil 'ts-gw-gate-low state))
(make-event (ts-gw-prove-port t t 'ts-gw-gate-high state))
(make-event (ts-gw-prove-port nil nil 'ts-gw-up-low state))
(make-event (ts-gw-prove-port nil t 'ts-gw-up-high state))
(defun ts-gw-writers (gatep) (if gatep '(67 68 70 83) '(71 72 74)))
(defun ts-gw-guard (gatep age)
 (m5d-vg-all (list (ts-gm-clock (ts-gw-writers gatep) age) (ts-head-clock-sized 8 (ts-gain-row)))))
(defun ts-gw-expected-base () (svex-call 'concat (list 5 0 (s14-public-limit-term 8 (ts-gain-row)))))
(defun ts-gw-guarded (gatep age addr actual)
 (ts-qd-selected (ts-gw-guard gatep age) (if addr (if actual (ts-gw-base gatep nil) (ts-gw-expected-base))
   (if actual (ts-gw-enable gatep nil) (if (equal age 7) 1 0)))))
(ts-factor-compare (ts-gw-guarded t 0 nil t) (ts-gw-guarded t 0 nil nil) ts-gw-gate-age-0)
(ts-factor-compare (ts-gw-guarded t 1 nil t) (ts-gw-guarded t 1 nil nil) ts-gw-gate-age-1)
(ts-factor-compare (ts-gw-guarded t 2 nil t) (ts-gw-guarded t 2 nil nil) ts-gw-gate-age-2)
(ts-factor-compare (ts-gw-guarded t 3 nil t) (ts-gw-guarded t 3 nil nil) ts-gw-gate-age-3)
(ts-factor-compare (ts-gw-guarded t 4 nil t) (ts-gw-guarded t 4 nil nil) ts-gw-gate-age-4)
(ts-factor-compare (ts-gw-guarded t 5 nil t) (ts-gw-guarded t 5 nil nil) ts-gw-gate-age-5)
(ts-factor-compare (ts-gw-guarded t 6 nil t) (ts-gw-guarded t 6 nil nil) ts-gw-gate-age-6)
(ts-factor-compare (ts-gw-guarded t 7 nil t) (ts-gw-guarded t 7 nil nil) ts-gw-gate-age-7)
(ts-factor-compare (ts-gw-guarded t 7 t t) (ts-gw-guarded t 7 t nil) ts-gw-gate-row)
(ts-factor-compare (ts-gw-guarded nil 0 nil t) (ts-gw-guarded nil 0 nil nil) ts-gw-up-age-0)
(ts-factor-compare (ts-gw-guarded nil 1 nil t) (ts-gw-guarded nil 1 nil nil) ts-gw-up-age-1)
(ts-factor-compare (ts-gw-guarded nil 2 nil t) (ts-gw-guarded nil 2 nil nil) ts-gw-up-age-2)
(ts-factor-compare (ts-gw-guarded nil 3 nil t) (ts-gw-guarded nil 3 nil nil) ts-gw-up-age-3)
(ts-factor-compare (ts-gw-guarded nil 4 nil t) (ts-gw-guarded nil 4 nil nil) ts-gw-up-age-4)
(ts-factor-compare (ts-gw-guarded nil 5 nil t) (ts-gw-guarded nil 5 nil nil) ts-gw-up-age-5)
(ts-factor-compare (ts-gw-guarded nil 6 nil t) (ts-gw-guarded nil 6 nil nil) ts-gw-up-age-6)
(ts-factor-compare (ts-gw-guarded nil 7 nil t) (ts-gw-guarded nil 7 nil nil) ts-gw-up-age-7)
(ts-factor-compare (ts-gw-guarded nil 7 t t) (ts-gw-guarded nil 7 t nil) ts-gw-up-row)

(local (defthmd ts-gw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-gw-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-gw-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-gw-known-equality ts-gw-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-gw-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-gw-eight-bit-limit
 (implies (unsigned-byte-p 8 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 8 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-gw-index-width
 (implies (unsigned-byte-p 8 row) (unsigned-byte-p 9 row)) :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-gw-row-offset
 (implies (unsigned-byte-p 8 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-gw-expected-base) env) (* 32 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-gw-expected-base ts-row-eval-constant-width-concat ts-gw-eight-bit-limit
    ts-gw-index-width ts-sampler-row-base-numerical-value ts-row-eval-of-integer (:e integerp) (:e natp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-gw-clock-p (gatep pc age row env)
 (and (member-equal pc (ts-gw-writers gatep)) (ts-norm-age-p age) (ts-factor-clock-p pc age env)
      (unsigned-byte-p 8 row) (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-gw-port-guard-is-one
 (implies (ts-gw-clock-p gatep pc age row env) (equal (svex-eval (ts-gw-guard gatep age) env) 1))
 :hints (("Goal" :cases (gatep) :in-theory (union-theories '(ts-gw-writers ts-gw-clock-p ts-gw-guard ts-gm-clock ts-factor-clock-p
     ts-gw-sites-equality ts-gw-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-gw-eval-bitand
     ts-row-eval-of-integer ts-norm-age-p member-equal (:e integer-listp) (:e integerp) (:e 4vec-bitand)
     endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-guarded-ports
 (implies (and (booleanp gatep) (ts-norm-age-p age) (booleanp addr) (implies addr (equal age 7)))
  (equal (svex-eval (ts-gw-guarded gatep age addr t) env) (svex-eval (ts-gw-guarded gatep age addr nil) env)))
 :hints (("Goal" :cases (gatep addr)
    :use (ts-gw-gate-age-0 ts-gw-gate-age-1 ts-gw-gate-age-2 ts-gw-gate-age-3 ts-gw-gate-age-4 ts-gw-gate-age-5 ts-gw-gate-age-6 ts-gw-gate-age-7 ts-gw-gate-row ts-gw-up-age-0 ts-gw-up-age-1 ts-gw-up-age-2 ts-gw-up-age-3 ts-gw-up-age-4 ts-gw-up-age-5 ts-gw-up-age-6 ts-gw-up-age-7 ts-gw-up-row)
   :in-theory (union-theories '(ts-norm-age-p booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-planes-have-identical-controls
 (and (equal (ts-gw-enable gatep t) (ts-gw-enable gatep nil))
      (equal (ts-gw-base gatep t) (ts-gw-base gatep nil)))
 :hints (("Goal" :cases (gatep) :in-theory (union-theories '(ts-gw-enable ts-gw-base ts-gw-selector ts-gw-raw ts-gw-path
       (:e ts-add-reg) (:e ts-mw-path) (:e ts-head-activation-argument) (:e ts-head-activation-write-shift) (:e equal))
      (theory 'minimal-theory))))))
(defthmd ts-gw-gate-and-up-instructions-write-at-retirement-to-the-addressed-row
 (implies (and (booleanp gatep) (booleanp high) (ts-gw-clock-p gatep pc age row env))
  (and (equal (svex-eval (ts-gw-enable gatep high) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-gw-base gatep high) env) (* 32 row)))))
 :hints (("Goal" :use (ts-gw-port-guard-is-one (:instance ts-gw-guarded-ports (addr nil))
    (:instance ts-gw-guarded-ports (age 7) (addr t))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gw-guard gatep age)) (rhs (ts-gw-enable gatep nil)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gw-guard gatep age)) (rhs 1))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gw-guard gatep age)) (rhs 0))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gw-guard gatep 7)) (rhs (ts-gw-base gatep nil)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gw-guard gatep 7)) (rhs (ts-gw-expected-base))))
    :cases ((equal age 7) high)
    :in-theory (union-theories '(ts-gw-clock-p ts-gw-guarded ts-qd-selected ts-gw-row-offset ts-gw-planes-have-identical-controls
       ts-row-eval-of-integer booleanp (:e booleanp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; A 32-lane write changes one entire row, including its four-valued contents.
(local (defthmd ts-gw-one-lane-of-a-whole-word-write
 (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (unsigned-byte-p 5 off) (equal (len lanes) 32)
               (equal (svex-eval base env) (* 32 row)))
  (equal (4vec-part-select off 1 (4vec-part-select (* 32 probe) 32 (svex-eval (ts-row-install-lanes 32 base lanes old) env)))
    (4vec-part-select off 1 (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
          (4vec-part-select (* 32 probe) 32 (svex-eval old env))))))
 :hints (("Goal" :use (ts-row-install-alters-one-address
   (:instance ts-row-lane-of-read-word-is-the-physical-memory-bit (row probe) (word (svex-eval (ts-row-install-lanes 32 base lanes old) env)))
   (:instance ts-row-lane-of-read-word-is-the-physical-memory-bit (row probe) (word (svex-eval old env)))
   (:instance ts-sampler-packed-svex-bit-is-the-addressed-term (bits lanes)))
   :cases ((equal probe row))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-plane-index
 (implies (and (posp n) (<= n 32)) (and (unsigned-byte-p 5 (1- n)) (natp (1- n)) (<= (1- n) 32)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-gw-every-bit-of-the-updated-row
 (implies (and (natp n) (<= n 32) (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (equal (len lanes) 32)
         (equal (svex-eval base env) (* 32 row)))
  (equal (ts-norm-low-slices n (4vec-part-select (* 32 probe) 32 (svex-eval (ts-row-install-lanes 32 base lanes old) env)))
         (ts-norm-low-slices n (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
             (4vec-part-select (* 32 probe) 32 (svex-eval old env))))))
 :hints (("Goal" :induct (ts-norm-low-slices n a) :in-theory (union-theories '((:induction ts-norm-low-slices) zp natp ts-norm-low-slices) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-gw-plane-index (:instance ts-gw-one-lane-of-a-whole-word-write (off (1- n))))
      :in-theory (union-theories '(ts-norm-low-slices posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-gw-equal-bits-give-equal-planes
 (implies (equal (ts-norm-low-slices 32 a) (ts-norm-low-slices 32 b))
   (equal (4vec-concat 32 a 0) (4vec-concat 32 b 0))) :rule-classes nil))
(defthmd ts-gw-a-thirty-two-lane-write-replaces-just-the-addressed-word
 (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (equal (len lanes) 32)
               (equal (svex-eval base env) (* 32 row)))
  (equal (4vec-concat 32 (4vec-part-select (* 32 probe) 32 (svex-eval (ts-row-install-lanes 32 base lanes old) env)) 0)
         (4vec-concat 32 (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
           (4vec-part-select (* 32 probe) 32 (svex-eval old env))) 0)))
 :hints (("Goal" :use ((:instance ts-gw-every-bit-of-the-updated-row (n 32))
     (:instance ts-gw-equal-bits-give-equal-planes
         (a (4vec-part-select (* 32 probe) 32 (svex-eval (ts-row-install-lanes 32 base lanes old) env)))
         (b (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env) (4vec-part-select (* 32 probe) 32 (svex-eval old env))))))
     :in-theory (union-theories '((:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-gw-plane-ignores-upper-framing
  (implies (unsigned-byte-p 9 row)
   (equal (4vec-part-select (* 32 row) 32 (4vec-concat 16384 word 0)) (4vec-part-select (* 32 row) 32 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-gw-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-ram-binding
 (implies (and (booleanp gatep) (booleanp high)) (equal (svex-eval (ts-gw-raw gatep high nil) (ts-qn-env p prior))
       (svex-env-lookup (s14-public-register-key (ts-gw-path gatep high)) prior)))
 :hints (("Goal" :cases (gatep high) :use ((:instance ts-gw-old-register-lookup (path (ts-gw-path gatep high))))
    :in-theory (union-theories '(booleanp ts-gw-raw (:e ts-gw-path) (:e ts-head-weight-path-compatible-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-bank-update
 (let ((en (svex-eval (ts-gw-enable gatep high) env)) (old (ts-gw-raw gatep high nil)))
  (implies (and (booleanp gatep) (booleanp high) (bitp en)) (equal (svex-eval (ts-gw-raw gatep high t) env)
   (4vec-concat 16384 (if (equal en 1) (svex-eval (ts-row-install-lanes 32 (ts-gw-base gatep high) (ts-ow-data high) old) env)
                              (svex-eval old env)) 0))))
 :hints (("Goal" :cases (gatep high) :use (ts-gw-gate-low ts-gw-gate-high ts-gw-up-low ts-gw-up-high)
  :in-theory (union-theories '(booleanp ts-gw-pair ts-gw-expected svex-rewrite-top-correct ts-row-eval-constant-width-concat
       ts-row-eval-enabled-expression ts-row-eval-of-integer (:e natp) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-gw-plane (gatep high probe prior)
 (4vec-part-select (* 32 probe) 32 (svex-env-lookup (s14-public-register-key (ts-gw-path gatep high)) prior)))
(defun ts-gw-word (gatep probe prior)
 (ts-addr-pack (ts-gw-plane gatep nil probe prior) (ts-gw-plane gatep t probe prior)))
(local (defthmd ts-gw-eval-slice
 (implies (and (natp start) (natp width))
  (equal (svex-eval (svex-call 'partsel (list start width form)) env) (4vec-part-select start width (svex-eval form env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-gw-bus-slice-value
 (implies (booleanp high)
  (equal (svex-eval (ts-ow-plane-bus high) env)
    (4vec-part-select (if high 32 0) (if high 8 32) (svex-eval (ts-head-score-word-form "head_score" 40) env))))
 :hints (("Goal" :cases (high) :use (ts-ow-low-plane-is-the-low-result-slice ts-ow-high-plane-is-the-high-result-slice)
   :in-theory (union-theories '(booleanp ts-ow-bus-slice ts-row-eval-of-integer ts-gw-eval-slice
    (:e integerp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-thirty-two-data-inputs
 (implies (booleanp high) (equal (len (ts-ow-data high)) 32))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp (:e ts-ow-data) (:e len) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-gw-framed-next-word
 (implies (and (unsigned-byte-p 9 probe) (equal next (4vec-concat 16384 word 0)))
   (equal (4vec-concat 32 (4vec-part-select (* 32 probe) 32 next) 0)
          (4vec-concat 32 (4vec-part-select (* 32 probe) 32 word) 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-gw-plane-ignores-upper-framing) (theory 'minimal-theory))))))
(local (defthmd ts-gw-plane-after-a-write
 (let* ((env (ts-qn-env p prior)) (word (svex-eval (ts-head-score-word-form "head_score" 40) env)))
  (implies (and (booleanp gatep) (booleanp high) (unsigned-byte-p 9 probe) (ts-qn-bits-p p) (ts-gw-clock-p gatep pc age row env))
   (equal (4vec-concat 32 (ts-gw-plane gatep high probe (ts-row-state-after prior p)) 0)
    (4vec-concat 32 (if (and (equal age 7) (equal row probe))
         (4vec-part-select (if high 32 0) (if high 8 32) word) (ts-gw-plane gatep high probe prior)) 0))))
 :hints (("Goal" :use ((:instance ts-gw-gate-and-up-instructions-write-at-retirement-to-the-addressed-row (env (ts-qn-env p prior)))
      (:instance ts-gw-bank-update (env (ts-qn-env p prior))) ts-gw-ram-binding
      ts-gw-index-width ts-gw-thirty-two-data-inputs
      (:instance ts-gw-framed-next-word (next (svex-eval (ts-gw-raw gatep high t) (ts-qn-env p prior)))
            (word (svex-eval (ts-row-install-lanes 32 (ts-gw-base gatep high) (ts-ow-data high) (ts-gw-raw gatep high nil)) (ts-qn-env p prior))))
      (:instance ts-gw-framed-next-word (next (svex-eval (ts-gw-raw gatep high t) (ts-qn-env p prior)))
            (word (svex-eval (ts-gw-raw gatep high nil) (ts-qn-env p prior))))
      (:instance ts-gw-bus-slice-value (env (ts-qn-env p prior)))
      (:instance ts-gw-a-thirty-two-lane-write-replaces-just-the-addressed-word (env (ts-qn-env p prior))
          (base (ts-gw-base gatep high)) (lanes (ts-ow-data high)) (old (ts-gw-raw gatep high nil)))
      (:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-gw-path gatep high)) (rst (car p)) (rx (cadr p))))
    :cases ((equal age 7) (equal probe row))
    :in-theory (union-theories '(ts-gw-clock-p ts-qn-bits-p ts-gw-plane ts-gw-raw ts-qn-env ts-add-reg ts-row-state-after
      ts-gw-plane-ignores-upper-framing ts-ow-plane-bus svex-rewrite-top-correct (:e bitp) (:e equal) car-cons cdr-cons)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-gw-pack-ignores-both-physical-frames
 (equal (ts-addr-pack (4vec-concat 32 lo 0) (4vec-concat 32 hi 0)) (ts-addr-pack lo hi)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-gw-packing-the-store-bus-recovers-all-forty-bits
 (equal (ts-addr-pack (4vec-part-select 0 32 data) (4vec-part-select 32 8 data)) (4vec-concat 40 data 0)) :rule-classes nil))
(defthmd ts-gw-the-gate-and-up-writers-install-the-full-forty-bit-result-and-preserve-all-other-rows
 (let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (store (and (equal age 7) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (booleanp gatep) (ts-gw-clock-p gatep pc age row env) (unsigned-byte-p 9 probe))
     (equal (ts-gw-word gatep probe (ts-row-state-after prior p))
            (if store (4vec-concat 40 data 0) (ts-gw-word gatep probe prior)))))
 :hints (("Goal" :use ((:instance ts-gw-plane-after-a-write (high t)) (:instance ts-gw-plane-after-a-write (high nil))
       (:instance ts-gw-pack-ignores-both-physical-frames (lo (ts-gw-plane gatep nil probe (ts-row-state-after prior p)))
            (hi (ts-gw-plane gatep t probe (ts-row-state-after prior p))))
       (:instance ts-gw-pack-ignores-both-physical-frames (lo (ts-gw-plane gatep nil probe prior)) (hi (ts-gw-plane gatep t probe prior)))
       (:instance ts-gw-pack-ignores-both-physical-frames (lo (4vec-part-select 0 32 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior))))
          (hi (4vec-part-select 32 8 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior)))))
       (:instance ts-gw-packing-the-store-bus-recovers-all-forty-bits (data (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior)))))
    :cases ((and (equal age 7) (equal row probe)))
    :in-theory (union-theories '(ts-gw-word (:e booleanp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


; Classify all other instructions, including the intervening SwiGLU operations.
(defun ts-gw-inactive-port (gatep)
 (ts-qd-selected (ts-ret-inactive (ts-gw-writers gatep)) (ts-gw-enable gatep nil)))
(ts-factor-compare (ts-gw-inactive-port t) (ts-sscan-zero) ts-gw-nonwriters-disable-gate)
(ts-factor-compare (ts-gw-inactive-port nil) (ts-sscan-zero) ts-gw-nonwriters-disable-up)
(local (defthmd ts-gw-reached-nonwriter
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (integer-listp writers) (unsigned-byte-p 8 pc) (not (member-equal pc writers)))
     (equal (svex-eval (ts-ret-inactive writers) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-inactive ts-gw-sites-equality ts-gw-known-equality
      ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-gw-eval-bitand ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-nonwriter-keeps-the-bank
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
 (implies (and (booleanp gatep) (booleanp high) (unsigned-byte-p 8 pc) (not (member-equal pc (ts-gw-writers gatep))))
  (equal (svex-eval (ts-gw-raw gatep high t) env) (4vec-concat 16384 (svex-eval (ts-gw-raw gatep high nil) env) 0))))
 :hints (("Goal" :cases (gatep high) :use (ts-gw-nonwriters-disable-gate ts-gw-nonwriters-disable-up ts-gw-bank-update
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-ret-inactive (ts-gw-writers gatep))) (rhs (ts-gw-enable gatep nil))))
    :in-theory (union-theories '(booleanp ts-gw-writers ts-gw-inactive-port ts-sscan-zero ts-qd-selected ts-gw-reached-nonwriter
       ts-gw-planes-have-identical-controls ts-row-eval-of-integer (:e bitp) (:e booleanp) (:e integer-listp) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gw-nonwriter-keeps-the-original-projection-lanes
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (booleanp gatep) (ts-qn-bits-p p) (unsigned-byte-p 9 probe) (booleanp high) (unsigned-byte-p 8 pc) (not (member-equal pc (ts-gw-writers gatep))))
    (equal (ts-gw-plane gatep high probe (ts-row-state-after prior p)) (ts-gw-plane gatep high probe prior))))
 :hints (("Goal" :use ((:instance ts-gw-nonwriter-keeps-the-bank (env (ts-qn-env p prior)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-gw-path gatep high)) (rst (car p)) (rx (cadr p)))
       (:instance ts-gw-plane-ignores-upper-framing (row probe) (word (svex-eval (ts-gw-raw gatep high nil) (ts-qn-env p prior))))
       ts-gw-ram-binding)
   :in-theory (union-theories '(ts-gw-plane ts-add-reg ts-gw-raw ts-qn-env ts-qn-bits-p ts-row-state-after
             car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (implies (and (booleanp gatep) (ts-qn-bits-p p) (unsigned-byte-p 9 probe) (unsigned-byte-p 8 pc) (not (member-equal pc (ts-gw-writers gatep))))
    (equal (ts-gw-word gatep probe (ts-row-state-after prior p)) (ts-gw-word gatep probe prior))))
 :hints (("Goal" :use ((:instance ts-gw-nonwriter-keeps-the-original-projection-lanes (high nil))
                       (:instance ts-gw-nonwriter-keeps-the-original-projection-lanes (high t)))
  :in-theory (union-theories '(ts-gw-word (:e booleanp) (:e equal)) (theory 'minimal-theory)))))

(local (fgl::def-fgl-thm ts-gw-low-sixteen-of-packed-planes
 (equal (4vec-concat 16 (ts-addr-pack lo hi) 0) (4vec-concat 16 lo 0)) :rule-classes nil))
(defthmd ts-gw-the-gate-vector-consumed-by-the-final-projection-is-the-low-sixteen-bits-of-this-bank
 (equal (ts-ac-source-word t row prior) (4vec-concat 16 (ts-gw-word t row prior) 0))
 :hints (("Goal" :use ((:instance ts-gw-low-sixteen-of-packed-planes (lo (ts-gw-plane t nil row prior)) (hi (ts-gw-plane t t row prior))))
   :in-theory (union-theories '(ts-gw-word ts-gw-plane ts-gw-path ts-ac-plane-word ts-ac-source-word ts-ac-path ts-ac-name (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
