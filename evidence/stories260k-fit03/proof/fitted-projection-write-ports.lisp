; Verify the storage enables, addresses and 40 data lanes of the two physical projection banks.
(in-package "SV")
(include-book "fitted-residual-loop-sampling" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Compare the physical RAM next-state equations to the native 32-lane write in each plane.
(defun ts-ow-base (high)
 (ts-head-activation-argument 0 (ts-head-activation-write-shift 24 (ts-pv-update high))))
(defun ts-ow-data (high)
 (if high (append (ts-head-score-word-bits "head_score" 32 8) (repeat 24 0))
          (ts-head-score-word-bits "head_score" 0 32)))
(defun ts-ow-expected (high)
 (let* ((old (ts-pv-raw high nil)) (base (ts-ow-base high)) (update (ts-row-install-lanes 32 base (ts-ow-data high) old)))
   (svex-rewrite-top (svex-call 'concat (list 16384 (svex-call '?* (list (ts-pv-enable high) update old)) 0)))))
(defun ts-ow-pair (high) (list (ts-pv-raw high t) (ts-ow-expected high)))
(local (defun ts-ow-prove-port (high name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((pair (ts-ow-pair high)) (leaves (ts-row-form-leaves 50 (car pair) (cadr pair)))
      (- (cw "Checking the ~x0 residual projection plane, ~x1 write-leaf comparisons.~%" high (len leaves)))
      (proofs (ts-row-form-leaf-certificates leaves)))
 (value `(defthmd ,name
   (equal (svex-eval (car (ts-ow-pair ,high)) env) (svex-eval (cadr (ts-ow-pair ,high)) env))
   :hints (("Goal" :use ((:instance ts-row-form-certificates-entail-edge-equivalence (fuel 50)
          (a (car (ts-ow-pair ,high))) (b (cadr (ts-ow-pair ,high))) (proofs ',proofs)))
     :in-theory (union-theories '((:e ts-ow-pair) (:e car) (:e cdr) (:e ts-row-form-leaf-certificates-ok) (:e ts-row-form-leaves))
                (theory 'minimal-theory)) :do-not-induct t)))))))
(make-event (ts-ow-prove-port nil 'ts-ow-low-port state))
(make-event (ts-ow-prove-port t 'ts-ow-high-port state))

; Recover the shared store pulse and its row address at each of the six instructions.
(local (defthmd ts-ow-two-banks-use-identical-write-controls
 (and (equal (ts-pv-enable t) (ts-pv-enable nil)) (equal (ts-ow-base t) (ts-ow-base nil)))
 :hints (("Goal" :in-theory (union-theories '((:e ts-pv-enable) (:e ts-ow-base) (:e equal)) (theory 'minimal-theory))))))
(defun ts-ow-guard (age)
 (m5d-vg-all (list (ts-gm-clock *ts-proj-writers* age) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-ow-row-address () (svex-call 'concat (list 5 0 (s14-public-limit-term 6 (ts-gain-row)))))
(defun ts-ow-address (actual) (ts-qd-selected (ts-ow-guard 7) (if actual (ts-ow-base nil) (ts-ow-row-address))))
(defun ts-ow-strobe (age actual) (ts-qd-selected (ts-ow-guard age) (if actual (ts-pv-enable nil) (if (equal age 7) 1 0))))
(ts-factor-compare (ts-ow-address t) (ts-ow-address nil) ts-ow-all-writers-select-the-correct-address)
(ts-factor-compare (ts-ow-strobe 0 t) (ts-ow-strobe 0 nil) ts-ow-write-enable-at-age-0)
(ts-factor-compare (ts-ow-strobe 1 t) (ts-ow-strobe 1 nil) ts-ow-write-enable-at-age-1)
(ts-factor-compare (ts-ow-strobe 2 t) (ts-ow-strobe 2 nil) ts-ow-write-enable-at-age-2)
(ts-factor-compare (ts-ow-strobe 3 t) (ts-ow-strobe 3 nil) ts-ow-write-enable-at-age-3)
(ts-factor-compare (ts-ow-strobe 4 t) (ts-ow-strobe 4 nil) ts-ow-write-enable-at-age-4)
(ts-factor-compare (ts-ow-strobe 5 t) (ts-ow-strobe 5 nil) ts-ow-write-enable-at-age-5)
(ts-factor-compare (ts-ow-strobe 6 t) (ts-ow-strobe 6 nil) ts-ow-write-enable-at-age-6)
(ts-factor-compare (ts-ow-strobe 7 t) (ts-ow-strobe 7 nil) ts-ow-write-enable-at-age-7)
(local (defthmd ts-ow-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ow-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-ow-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-ow-known-equality ts-ow-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-ow-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ow-six-bit-limit
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-ow-index-width
 (implies (unsigned-byte-p 6 row) (unsigned-byte-p 9 row)) :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ow-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-ow-row-address) env) (* 32 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-ow-row-address ts-row-eval-constant-width-concat ts-ow-six-bit-limit
    ts-ow-index-width ts-sampler-row-base-numerical-value ts-row-eval-of-integer (:e integerp) (:e natp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-addr-clock-p (pc age row env)
 (and (member-equal pc '(57 88)) (ts-factor-clock-p pc age env) (unsigned-byte-p 6 row) (equal (svex-eval (ts-gain-row) env) row)))
(defun ts-ow-clock-p (pc age row env)
 (and (member-equal pc *ts-proj-writers*) (ts-norm-age-p age) (ts-factor-clock-p pc age env)
      (unsigned-byte-p 6 row) (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-ow-port-guard-is-one
 (implies (ts-ow-clock-p pc age row env) (equal (svex-eval (ts-ow-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ow-clock-p ts-ow-guard ts-gm-clock ts-factor-clock-p
     ts-ow-sites-equality ts-ow-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-ow-eval-bitand
     ts-row-eval-of-integer ts-norm-age-p member-equal (:e integer-listp) (:e integerp) (:e 4vec-bitand)
     endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ow-enable-by-age
 (implies (ts-norm-age-p age)
    (equal (svex-eval (ts-ow-strobe age t) env) (svex-eval (ts-ow-strobe age nil) env)))
 :hints (("Goal" :use (ts-ow-write-enable-at-age-0 ts-ow-write-enable-at-age-1 ts-ow-write-enable-at-age-2 ts-ow-write-enable-at-age-3 ts-ow-write-enable-at-age-4 ts-ow-write-enable-at-age-5 ts-ow-write-enable-at-age-6 ts-ow-write-enable-at-age-7)
   :in-theory (union-theories '(ts-norm-age-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-ow-all-six-output-writers-have-the-correct-strobe-and-address
 (implies (ts-ow-clock-p pc age row env)
  (and (equal (svex-eval (ts-pv-enable nil) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-ow-base nil) env) (* 32 row)))))
 :hints (("Goal" :use (ts-ow-port-guard-is-one ts-ow-enable-by-age ts-ow-all-writers-select-the-correct-address
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ow-guard age)) (rhs (ts-pv-enable nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ow-guard age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ow-guard age)) (rhs 0))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ow-guard 7)) (rhs (ts-ow-row-address)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ow-guard 7)) (rhs (ts-ow-base nil))))
    :cases ((equal age 7))
    :in-theory (union-theories '(ts-ow-clock-p ts-ow-address ts-ow-strobe ts-qd-selected ts-ow-row-offset ts-row-eval-of-integer
      (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



; Reassemble the two planes into the complete addressed result at the following clock.
(local (defthmd ts-ow-ram-binding
 (implies (booleanp high) (equal (svex-eval (ts-pv-raw high nil) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp ts-pv-raw ts-add-reg ts-add-out-path
    ts-qn-env ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
    svex-env-lookup-of-append svar-fix-when-svar-p (:e ts-machine-tables) (:e s14-public-register-key)
    (:e svex-env-boundp) (:e svar-fix) (:e svar-p) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ow-bank-update
 (let ((en (svex-eval (ts-pv-enable high) env)) (old (ts-pv-raw high nil)))
   (implies (and (booleanp high) (bitp en))
    (equal (svex-eval (ts-pv-raw high t) env) (4vec-concat 16384
       (if (equal en 1) (svex-eval (ts-row-install-lanes 32 (ts-ow-base high) (ts-ow-data high) old) env)
                        (svex-eval old env)) 0))))
 :hints (("Goal" :cases (high) :use (ts-ow-low-port ts-ow-high-port)
    :in-theory (union-theories '(booleanp ts-ow-pair ts-ow-expected svex-rewrite-top-correct ts-row-eval-constant-width-concat
       ts-row-eval-enabled-expression ts-row-eval-of-integer (:e natp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ow-both-planes-follow-the-same-row
 (implies (and (booleanp high) (ts-ow-clock-p pc age row env))
  (and (equal (svex-eval (ts-pv-enable high) env) (if (equal age 7) 1 0))
       (implies (equal age 7) (equal (svex-eval (ts-ow-base high) env) (* 32 row)))))
 :hints (("Goal" :cases (high) :use (ts-ow-all-six-output-writers-have-the-correct-strobe-and-address ts-ow-two-banks-use-identical-write-controls)
    :in-theory (union-theories '(booleanp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ow-cell-bit (high row off prior)
 (s14-scratch-vector-bit 16384 (+ (* 32 row) off) (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
(defthmd ts-ow-all-six-projection-instructions-write-only-the-selected-row-of-both-banks
 (let ((env (ts-qn-env p prior)))
  (implies (and (booleanp high) (ts-qn-bits-p p) (ts-ow-clock-p pc age row env)
                (unsigned-byte-p 6 probe) (unsigned-byte-p 5 off))
   (equal (ts-ow-cell-bit high probe off (ts-row-state-after prior p))
          (if (and (equal age 7) (equal probe row)) (4vec-concat 1 (svex-eval (nth off (ts-ow-data high)) env) 0)
              (ts-ow-cell-bit high probe off prior)))))
 :hints (("Goal" :use ((:instance ts-ow-both-planes-follow-the-same-row (env (ts-qn-env p prior)))
       (:instance ts-ow-bank-update (env (ts-qn-env p prior))) ts-ow-ram-binding
       (:instance ts-ow-index-width (row probe)) ts-ow-index-width
       (:instance ts-row-probe-lane-is-in-range (row probe))
       (:instance ts-row-plane-bit-ignores-upper-framing (index (+ (* 32 probe) off))
                  (word (svex-eval (ts-pv-raw high nil) (ts-qn-env p prior))))
       (:instance ts-row-plane-bit-ignores-upper-framing (index (+ (* 32 probe) off))
                  (word (svex-eval (ts-row-install-lanes 32 (ts-ow-base high) (ts-ow-data high) (ts-pv-raw high nil)) (ts-qn-env p prior))))
       (:instance ts-row-install-alters-one-address (env (ts-qn-env p prior)) (base (ts-ow-base high)) (lanes (ts-ow-data high)) (old (ts-pv-raw high nil)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-add-out-path high "ram_MEM")) (rst (car p)) (rx (cadr p))))
   :cases ((equal age 7))
   :in-theory (union-theories '(ts-ow-clock-p ts-ow-cell-bit ts-pv-raw ts-add-reg ts-qn-env ts-qn-bits-p ts-row-state-after
                   (:e bitp) car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-ow-plane-bus (high) (svex-rewrite-top (ts-row-pack-bits (ts-ow-data high))))
(defun ts-ow-bus-slice (high)
 (svex-call 'partsel (list (if high 32 0) (if high 8 32) (ts-head-score-word-form "head_score" 40))))
(ts-factor-compare (ts-ow-plane-bus nil) (ts-ow-bus-slice nil) ts-ow-low-plane-is-the-low-result-slice)
(ts-factor-compare (ts-ow-plane-bus t) (ts-ow-bus-slice t) ts-ow-high-plane-is-the-high-result-slice)
(local (defthmd ts-ow-eval-slice
 (implies (and (natp start) (natp width))
  (equal (svex-eval (svex-call 'partsel (list start width form)) env) (4vec-part-select start width (svex-eval form env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-ow-bus-slice-value
 (implies (booleanp high)
  (equal (svex-eval (ts-ow-plane-bus high) env)
    (4vec-part-select (if high 32 0) (if high 8 32) (svex-eval (ts-head-score-word-form "head_score" 40) env))))
 :hints (("Goal" :cases (high) :use (ts-ow-low-plane-is-the-low-result-slice ts-ow-high-plane-is-the-high-result-slice)
   :in-theory (union-theories '(booleanp ts-ow-bus-slice ts-row-eval-of-integer ts-ow-eval-slice
    (:e integerp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ow-thirty-two-data-inputs
 (implies (booleanp high) (equal (len (ts-ow-data high)) 32))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp (:e ts-ow-data) (:e len) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ow-cell-and-word-share-each-lane
 (implies (and (unsigned-byte-p 6 probe) (unsigned-byte-p 5 off))
   (equal (4vec-part-select off 1 (ts-addr-plane-word high probe prior)) (ts-ow-cell-bit high probe off prior)))
 :hints (("Goal" :use ((:instance ts-row-lane-of-read-word-is-the-physical-memory-bit (row probe)
            (word (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
        (:instance ts-ow-index-width (row probe)))
       :in-theory (union-theories '(ts-addr-plane-word ts-ow-cell-bit) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ow-stored-word-has-the-result-on-each-lane
 (let* ((env (ts-qn-env p prior)) (store (and (equal age 7) (equal row probe))))
 (implies (and (booleanp high) (ts-qn-bits-p p) (ts-ow-clock-p pc age row env) (unsigned-byte-p 6 probe) (unsigned-byte-p 5 off))
  (equal (4vec-part-select off 1 (ts-addr-plane-word high probe (ts-row-state-after prior p)))
         (4vec-part-select off 1 (if store (svex-eval (ts-ow-plane-bus high) env) (ts-addr-plane-word high probe prior))))))
 :hints (("Goal" :use (ts-ow-all-six-projection-instructions-write-only-the-selected-row-of-both-banks ts-ow-cell-and-word-share-each-lane
   (:instance ts-ow-cell-and-word-share-each-lane (prior (ts-row-state-after prior p))) ts-ow-thirty-two-data-inputs
   (:instance ts-sampler-packed-svex-bit-is-the-addressed-term (bits (ts-ow-data high)) (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-ow-plane-bus svex-rewrite-top-correct unsigned-byte-p integer-range-p natp (:e expt)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-ow-thirty-two-equal-bits-give-equal-planes
 (implies (equal (ts-norm-low-slices 32 a) (ts-norm-low-slices 32 b))
   (equal (4vec-concat 32 a 0) (4vec-concat 32 b 0))) :rule-classes nil))
(local (defthmd ts-ow-plane-index
 (implies (and (posp n) (<= n 32)) (and (unsigned-byte-p 5 (1- n)) (natp (1- n)) (<= (1- n) 32)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-ow-both-result-planes-have-every-expected-lane
 (let* ((env (ts-qn-env p prior)) (store (and (equal age 7) (equal row probe))))
 (implies (and (natp n) (<= n 32) (booleanp high) (ts-qn-bits-p p) (ts-ow-clock-p pc age row env) (unsigned-byte-p 6 probe))
    (equal (ts-norm-low-slices n (ts-addr-plane-word high probe (ts-row-state-after prior p)))
           (ts-norm-low-slices n (if store (svex-eval (ts-ow-plane-bus high) env) (ts-addr-plane-word high probe prior))))))
 :hints (("Goal" :induct (ts-norm-low-slices n a) :in-theory (union-theories '((:induction ts-norm-low-slices) zp natp ts-norm-low-slices) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-ow-plane-index (:instance ts-ow-stored-word-has-the-result-on-each-lane (off (1- n))))
      :in-theory (union-theories '(ts-norm-low-slices posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ow-plane-word-after-each-write
 (let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
      (store (and (equal age 7) (equal row probe))))
 (implies (and (booleanp high) (ts-qn-bits-p p) (ts-ow-clock-p pc age row env) (unsigned-byte-p 6 probe))
    (equal (4vec-concat 32 (ts-addr-plane-word high probe (ts-row-state-after prior p)) 0)
           (4vec-concat 32 (if store (4vec-part-select (if high 32 0) (if high 8 32) data)
                              (ts-addr-plane-word high probe prior)) 0))))
 :hints (("Goal" :use ((:instance ts-ow-both-result-planes-have-every-expected-lane (n 32))
      (:instance ts-ow-bus-slice-value (env (ts-qn-env p prior)))
      (:instance ts-ow-thirty-two-equal-bits-give-equal-planes
        (a (ts-addr-plane-word high probe (ts-row-state-after prior p)))
        (b (if (and (equal age 7) (equal row probe)) (svex-eval (ts-ow-plane-bus high) (ts-qn-env p prior)) (ts-addr-plane-word high probe prior)))))
    :in-theory (union-theories '((:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-ow-pack-ignores-both-physical-frames
 (equal (ts-addr-pack (4vec-concat 32 lo 0) (4vec-concat 32 hi 0)) (ts-addr-pack lo hi)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-ow-packing-the-store-bus-recovers-all-forty-bits
 (equal (ts-addr-pack (4vec-part-select 0 32 data) (4vec-part-select 32 8 data)) (4vec-concat 40 data 0)) :rule-classes nil))
(defthmd ts-ow-each-projection-writer-stores-the-full-forty-bit-result-and-preserves-other-cells
 (let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (store (and (equal age 7) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (ts-ow-clock-p pc age row env) (unsigned-byte-p 6 probe))
     (equal (ts-addr-projection-word probe (ts-row-state-after prior p))
            (if store (4vec-concat 40 data 0) (ts-addr-projection-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-ow-plane-word-after-each-write (high t)) (:instance ts-ow-plane-word-after-each-write (high nil))
       (:instance ts-ow-pack-ignores-both-physical-frames (lo (ts-addr-plane-word nil probe (ts-row-state-after prior p)))
            (hi (ts-addr-plane-word t probe (ts-row-state-after prior p))))
       (:instance ts-ow-pack-ignores-both-physical-frames (lo (ts-addr-plane-word nil probe prior)) (hi (ts-addr-plane-word t probe prior)))
       (:instance ts-ow-pack-ignores-both-physical-frames (lo (4vec-part-select 0 32 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior))))
          (hi (4vec-part-select 32 8 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior)))))
       (:instance ts-ow-packing-the-store-bus-recovers-all-forty-bits (data (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior)))))
    :cases ((and (equal age 7) (equal row probe)))
    :in-theory (union-theories '(ts-addr-projection-word (:e booleanp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
