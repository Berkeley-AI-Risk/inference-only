; Characterize each fit03 cache plane on the actual rising clock, including preservation of every unaddressed four-valued memory cell.
(in-package "SV")
(include-book "fitted-trained-tape-through-rotary-cache-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-kcell-instance (v b p)
  (concatenate 'string (if v "vc_mem_bank[" "kc_mem_bank[") (str::natstr b) "].plane[" (str::natstr p) "].cell_ram"))
(defun ts-kcell-path (v b p reg) (cons "core" (cons (ts-kcell-instance v b p) reg)))
(defun ts-kcell-ram (v b p next) (ts-add-reg (ts-kcell-path v b p "ram_MEM") next))
(defun ts-kcell-arg (n form) (ts-head-activation-argument n form))
(defun ts-kcell-select (v b p) (ts-kcell-arg 1 (ts-kcell-ram v b p t)))
(defun ts-kcell-write (v b p) (ts-kcell-arg 1 (ts-kcell-select v b p)))
(defun ts-kcell-enable (v b) (ts-kcell-arg 0 (ts-kcell-select v b 0)))
(defun ts-kcell-address (v) (ts-kcell-arg 0 (ts-kcell-write v 0 0)))
(defun ts-kcell-data (v p) (ts-kcell-arg 3 (ts-kcell-write v 0 p)))
(defun ts-kcell-next (v b p)
 (let* ((old (ts-kcell-ram v b p nil)) (body (svex-call 'partinst (list (ts-kcell-address v) 1 old (ts-kcell-data v p)))))
     (svex-call 'concat (list 16384 (svex-call '?* (list (ts-kcell-enable v b) body old)) 0))))
(defun ts-kcell-checked-p (v b n)
 (if (zp n) t (and (hons-equal (ts-kcell-ram v b (1- n) t) (ts-kcell-next v b (1- n))) (ts-kcell-checked-p v b (1- n)))))

(local (assert-event (and (ts-kcell-checked-p nil 0 16) (ts-kcell-checked-p nil 1 16)
        (ts-kcell-checked-p t 0 16) (ts-kcell-checked-p t 1 16))))
(local (defthmd ts-kcell-plane-below
 (implies (and (natp p) (natp n) (< p n) (ts-kcell-checked-p v b n)) (equal (ts-kcell-ram v b p t) (ts-kcell-next v b p)))
 :hints (("Goal" :induct (ts-kcell-checked-p v b n) :in-theory (e/d (ts-kcell-checked-p hons-equal) (ts-kcell-ram ts-kcell-next))))))
(defthmd ts-kcell-all-64-cache-planes-implement-the-addressed-one-bit-write-or-hold
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16))
    (equal (ts-kcell-ram v b p t) (ts-kcell-next v b p)))
 :hints (("Goal" :use ((:instance ts-kcell-plane-below (n 16)))
     :cases ((equal v t) (equal b 0)) :in-theory (union-theories '(booleanp bitp (:e natp) (:e equal) (:e ts-kcell-checked-p)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-kcell-eval-update
 (equal (svex-eval (svex-call 'partinst (list addr 1 old data)) env)
   (4vec-part-install (svex-eval addr env) 1 (svex-eval old env) (svex-eval data env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply ts-row-eval-of-integer) (4vec-part-install))))))
(local (defthmd ts-kcell-selected-write
 (implies (bitp (svex-eval en env))
   (equal (svex-eval (svex-call '?* (list en yes no)) env) (if (equal (svex-eval en env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-?* 3vec-?* 4vec-fix)))))
(defthmd ts-kcell-the-next-cache-plane-is-the-one-bit-write-at-the-common-address
 (let ((we (svex-eval (ts-kcell-enable v b) env)) (wa (svex-eval (ts-kcell-address v) env))
       (old (svex-eval (ts-kcell-ram v b p nil) env)) (d (svex-eval (ts-kcell-data v p) env)))
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16) (bitp we))
   (equal (svex-eval (ts-kcell-ram v b p t) env)
     (4vec-concat 16384 (if (equal we 1) (4vec-part-install wa 1 old d) old) 0))))
 :hints (("Goal" :use (ts-kcell-all-64-cache-planes-implement-the-addressed-one-bit-write-or-hold)
   :in-theory (union-theories '(ts-kcell-next ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-kcell-eval-update ts-kcell-selected-write
       (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-kcell-framed-probe
 (implies (unsigned-byte-p 14 probe)
     (equal (4vec-part-select probe 1 (4vec-concat 16384 word 0)) (4vec-part-select probe 1 word)))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
             2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
           (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-kcell-probe-after-install
 (implies (and (natp wa) (natp probe))
  (equal (4vec-part-select probe 1 (4vec-part-install wa 1 old val))
         (if (equal wa probe) (4vec-part-select 0 1 val) (4vec-part-select probe 1 old))))
 :hints (("Goal" :cases ((equal wa probe) (< wa probe))
          :in-theory (e/d (4vec-part-select 4vec-part-install 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
             2vec-p 2vec->val 2vec bitops::logbitp-of-logapp-split natp bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
           (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-kcell-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-kcell-word (v b p prior) (svex-env-lookup (s14-public-register-key (ts-kcell-path v b p "ram_MEM")) prior))
(defun ts-kcell-bit (v b p probe prior) (4vec-part-select probe 1 (ts-kcell-word v b p prior)))
(local (defun ts-kcell-names-ok (v b n)
 (if (zp n) t (and (ts-head-weight-path-compatible-p (ts-kcell-path v b (1- n) "ram_MEM")) (ts-kcell-names-ok v b (1- n))))))
(local (defthmd ts-kcell-name-below
 (implies (and (natp p) (natp n) (< p n) (ts-kcell-names-ok v b n))
   (ts-head-weight-path-compatible-p (ts-kcell-path v b p "ram_MEM")))
 :hints (("Goal" :induct (ts-kcell-names-ok v b n) :in-theory (e/d (ts-kcell-names-ok) (ts-kcell-path ts-head-weight-path-compatible-p))))))
(local (defthmd ts-kcell-path-compatible
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16)) (ts-head-weight-path-compatible-p (ts-kcell-path v b p "ram_MEM")))
 :hints (("Goal" :use ((:instance ts-kcell-name-below (n 16))) :cases ((equal v t) (equal b 0))
       :in-theory (union-theories '(booleanp bitp (:e natp) (:e ts-kcell-names-ok) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kcell-before
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16))
 (equal (svex-eval (ts-kcell-ram v b p nil) (ts-qn-env pin prior)) (ts-kcell-word v b p prior)))
 :hints (("Goal" :use (ts-kcell-path-compatible (:instance ts-kcell-old-register-lookup (p pin) (path (ts-kcell-path v b p "ram_MEM"))))
      :in-theory (union-theories '(ts-kcell-ram ts-kcell-word) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kcell-after
 (implies (ts-qn-bits-p pin)
 (equal (ts-kcell-word v b p (ts-row-state-after prior pin)) (svex-eval (ts-kcell-ram v b p t) (ts-qn-env pin prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-kcell-path v b p "ram_MEM"))
      (rst (car pin)) (rx (cadr pin))))
   :in-theory (union-theories '(ts-kcell-word ts-row-state-after ts-kcell-ram ts-add-reg ts-qn-bits-p ts-qn-env (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kcell-probe-result
 (implies (and (unsigned-byte-p 14 probe) (unsigned-byte-p 14 addr))
   (equal (4vec-part-select probe 1 (4vec-concat 16384 (if (equal we 1) (4vec-part-install addr 1 old data) old) 0))
          (if (and (equal we 1) (equal probe addr)) (4vec-part-select 0 1 data) (4vec-part-select probe 1 old))))
 :hints (("Goal" :use ((:instance ts-kcell-framed-probe (word (if (equal we 1) (4vec-part-install addr 1 old data) old)))
        (:instance ts-kcell-probe-after-install (wa addr) (val data)))
   :cases ((equal we 1)) :in-theory (union-theories '(unsigned-byte-p natp integer-range-p (:e expt) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kcell-one-fitted-clock-only-overwrites-the-addressed-bit-in-an-enabled-cache-plane
 (let* ((env (ts-qn-env pin prior)) (we (svex-eval (ts-kcell-enable v b) env)) (addr (svex-eval (ts-kcell-address v) env))
        (data (svex-eval (ts-kcell-data v p) env)))
 (implies (and (ts-qn-bits-p pin) (booleanp v) (bitp b) (natp p) (< p 16)
       (bitp we) (unsigned-byte-p 14 addr) (unsigned-byte-p 14 probe))
    (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin))
       (if (and (equal we 1) (equal probe addr)) (4vec-part-select 0 1 data) (ts-kcell-bit v b p probe prior)))))
 :hints (("Goal" :use ((:instance ts-kcell-probe-result (addr (svex-eval (ts-kcell-address v) (ts-qn-env pin prior)))
        (we (svex-eval (ts-kcell-enable v b) (ts-qn-env pin prior))) (old (ts-kcell-word v b p prior))
        (data (svex-eval (ts-kcell-data v p) (ts-qn-env pin prior)))))

   :cases ((equal (svex-eval (ts-kcell-enable v b) (ts-qn-env pin prior)) 1))
   :in-theory (union-theories '(ts-kcell-bit ts-kcell-before ts-kcell-after ts-kcell-the-next-cache-plane-is-the-one-bit-write-at-the-common-address (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
