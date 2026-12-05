; Check all seven attention write planes and drive the two dot-product results to the correct physical store ports.
(in-package "SV")
(include-book "fitted-trained-attention-sum-operand-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-aw-banks* '(:score :prob :att))
(defun ts-aw-ram (bank plane next) (ts-add-reg (ts-ard-path bank plane "ram_MEM") next))
(defun ts-aw-select (bank plane) (ts-kcell-arg 1 (ts-aw-ram bank plane t)))
(defun ts-aw-enable (bank plane) (ts-kcell-arg 0 (ts-aw-select bank plane)))
(defun ts-aw-update (bank plane) (ts-kcell-arg 1 (ts-aw-select bank plane)))
(defun ts-aw-lane (bank plane bit)
 (ts-head-activation-write-shift (logxor bit (if (ts-ard-wide bank) 24 8)) (ts-aw-update bank plane)))
(defun ts-aw-base (bank plane) (ts-kcell-arg 0 (ts-aw-lane bank plane 0)))
(defun ts-aw-inputs (bank plane n)
 (if (zp n) nil (let ((bit (- (ts-ard-width bank) n)))
   (cons (ts-kcell-arg 3 (ts-aw-lane bank plane bit)) (ts-aw-inputs bank plane (1- n))))))
(defun ts-aw-data (bank plane) (ts-aw-inputs bank plane (ts-ard-width bank)))
(defun ts-aw-expected (bank plane)
 (let* ((base (ts-aw-base bank plane)) (old (ts-aw-ram bank plane nil)) (inputs (ts-aw-data bank plane))
        (update (if (ts-ard-wide bank) (ts-row-install-lanes 32 base inputs old) (ts-head-activation-install-lanes 16 base inputs old))))
  (svex-call 'concat (list 16384 (svex-call '?* (list (ts-aw-enable bank plane) update old)) 0))))
(defmacro ts-aw-check (bank plane)
 `(local (assert-event (hons-equal (svex-rewrite-top (ts-aw-ram ,bank ,plane t)) (svex-rewrite-top (ts-aw-expected ,bank ,plane))))))
(ts-aw-check :score 0)
(ts-aw-check :score 1)
(ts-aw-check :score 2)
(ts-aw-check :prob 0)
(ts-aw-check :prob 1)
(ts-aw-check :att 0)
(ts-aw-check :att 1)

(defthmd ts-aw-all-seven-attention-write-planes-implement-the-native-lane-update
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)))
   (equal (svex-eval (ts-aw-ram bank plane t) env) (svex-eval (ts-aw-expected bank plane) env)))
 :hints (("Goal" :use ((:instance svex-rewrite-top-correct (x (ts-aw-ram bank plane t))) (:instance svex-rewrite-top-correct (x (ts-aw-expected bank plane))))
    :in-theory (union-theories '(ts-ard-planes member-equal car-cons cdr-cons (:e svex-rewrite-top) (:e ts-aw-ram) (:e ts-aw-expected)
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-aw-planes-share-controls
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)))
   (and (equal (ts-aw-base bank plane) (ts-aw-base bank 0)) (equal (ts-aw-enable bank plane) (ts-aw-enable bank 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-ard-planes member-equal car-cons cdr-cons (:e ts-aw-base) (:e ts-aw-enable)
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-aw-fast (bank) (case bank (:score '(42 43)) (:prob '(48)) (otherwise '(50 51))))
(defun ts-aw-slow (bank) (case bank (:score '(45)) (:prob nil) (otherwise '(52))))
(defun ts-aw-strobe (bank)
 (svex-call 'bitor (list (svex-call 'bitand (list (ts-gm-sites (ts-aw-fast bank)) (m5d-vg-test '=== (ts-launch-observe :age) 7)))
     (svex-call 'bitand (list (ts-gm-sites (ts-aw-slow bank)) (m5d-vg-test '=== (ts-launch-observe :age) 127))))))
(defun ts-aw-en-port (bank actual)
 (ts-qd-selected (ts-qa-live) (if actual (ts-aw-enable bank 0) (ts-aw-strobe bank))))
(ts-factor-compare (ts-aw-en-port :score t) (ts-aw-en-port :score nil) ts-aw-score-enable)
(ts-factor-compare (ts-aw-en-port :prob t) (ts-aw-en-port :prob nil) ts-aw-prob-enable)
(ts-factor-compare (ts-aw-en-port :att t) (ts-aw-en-port :att nil) ts-aw-att-enable)
(defun ts-aw-site (pc) (case pc ((42 43 45) :score) (48 :probability) (51 :value-sum) (otherwise :normalize)))
(defun ts-aw-slot (pc) (if (member-equal pc '(45 52)) 127 7))
(defun ts-aw-addr-guard (pc)
 (let ((site (ts-aw-site pc)))
  (m5d-vg-all (list (ts-factor-cursor pc (ts-aw-slot pc)) (ts-head-clock-sized (if (eq site :normalize) 6 3) (ts-gain-row))
     (cond ((ts-ard-grid-p site) (ts-head-clock-sized 7 (ts-launch-observe :column)))
           ((ts-ard-component-p site) (ts-head-clock-sized 3 (ts-launch-observe :inner))) (t 1))))))
(defun ts-aw-addr-port (pc actual)
 (let* ((site (ts-aw-site pc)) (bank (ts-ard-bank site)))
  (ts-qd-selected (ts-aw-addr-guard pc) (if actual (ts-aw-base bank 0) (ts-ard-base-term site)))))
(ts-factor-compare (ts-aw-addr-port 42 t) (ts-aw-addr-port 42 nil) ts-aw-address-42)
(ts-factor-compare (ts-aw-addr-port 43 t) (ts-aw-addr-port 43 nil) ts-aw-address-43)
(ts-factor-compare (ts-aw-addr-port 45 t) (ts-aw-addr-port 45 nil) ts-aw-address-45)
(ts-factor-compare (ts-aw-addr-port 48 t) (ts-aw-addr-port 48 nil) ts-aw-address-48)
(ts-factor-compare (ts-aw-addr-port 50 t) (ts-aw-addr-port 50 nil) ts-aw-address-50)
(ts-factor-compare (ts-aw-addr-port 51 t) (ts-aw-addr-port 51 nil) ts-aw-address-51)
(ts-factor-compare (ts-aw-addr-port 52 t) (ts-aw-addr-port 52 nil) ts-aw-address-52)

(local (defthmd ts-aw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-aw-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-aw-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-aw-known-equality m5d-vg-all ts-aw-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-aw-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-aw-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-aw-known-equality ts-aw-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))

(local (defthmd ts-aw-live-on (implies (ts-qa-clock-p env) (equal (svex-eval (ts-qa-live) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-clock-p ts-qa-live ts-aw-known-equality ts-aw-eval-bitand
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
   (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))))))
(defun ts-aw-write-p (bank env)
 (let ((pc (svex-eval (ts-launch-observe :pc) env)) (age (svex-eval (ts-launch-observe :age) env)))
  (or (and (member-equal pc (ts-aw-fast bank)) (equal age 7)) (and (member-equal pc (ts-aw-slow bank)) (equal age 127)))))
(local (defthmd ts-aw-strobe-val
 (equal (svex-eval (ts-aw-strobe bank) env) (if (ts-aw-write-p bank env) 1 0))
 :hints (("Goal" :in-theory (union-theories '(ts-aw-write-p ts-aw-strobe ts-aw-fast ts-aw-slow ts-aw-sites-equality
   ts-aw-known-equality ts-aw-eval-bitand ts-aw-eval-bitor ts-row-eval-of-integer (:e integer-listp) (:e integerp)
   (:e 4vec-bitand) (:e 4vec-bitor) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-en-checks
 (implies (member-equal bank *ts-aw-banks*) (equal (svex-eval (ts-aw-en-port bank t) env) (svex-eval (ts-aw-en-port bank nil) env)))
 :hints (("Goal" :use (ts-aw-score-enable ts-aw-prob-enable ts-aw-att-enable)
 :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (ts-qa-clock-p env))
   (equal (svex-eval (ts-aw-enable bank plane) env) (if (ts-aw-write-p bank env) 1 0)))
 :hints (("Goal" :use (ts-aw-en-checks ts-aw-live-on ts-aw-planes-share-controls)
   :in-theory (union-theories '(ts-aw-en-port ts-aw-select-true ts-aw-strobe-val) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-aw-coord-p (site head col inner env)
 (and (member-equal site *ts-ard-sites*) (ts-ard-coordinates-p site head col inner) (equal (svex-eval (ts-gain-row) env) head)
  (equal (svex-eval (ts-launch-observe :column) env) col) (equal (svex-eval (ts-launch-observe :inner) env) inner)))
(local (defthmd ts-aw-index-value
 (implies (ts-aw-coord-p site head col inner env) (equal (svex-eval (ts-ard-index-term site) env) (ts-ard-index site head col inner)))
 :hints (("Goal" :in-theory (union-theories '(ts-aw-coord-p ts-ard-index-term ts-ard-index ts-ard-coordinates-p ts-ard-grid-p ts-ard-component-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) ts-rng-concat-on-integers
      acl2::unsigned-byte-p-forward (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-index-size
 (implies (and (member-equal site *ts-ard-sites*) (ts-ard-coordinates-p site head col inner))
   (unsigned-byte-p (if (ts-ard-wide (ts-ard-bank site)) 9 10) (ts-ard-index site head col inner)))
 :hints (("Goal" :in-theory (e/d (ts-ard-coordinates-p ts-ard-index ts-ard-wide ts-ard-bank ts-ard-grid-p ts-ard-component-p
   member-equal unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p) (logapp))))))
(local (defthmd ts-aw-times-sixteen
 (implies (unsigned-byte-p 10 row) (equal (4vec-concat 4 0 row) (* 16 row)))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p logapp ash unsigned-byte-p)))))
(local (defthmd ts-aw-base-value
 (implies (ts-aw-coord-p site head col inner env)
  (equal (svex-eval (ts-ard-base-term site) env) (* (ts-ard-width (ts-ard-bank site)) (ts-ard-index site head col inner))))
 :hints (("Goal" :use (ts-aw-index-value ts-aw-index-size) :cases ((ts-ard-wide (ts-ard-bank site)))
   :in-theory (union-theories '(ts-aw-coord-p ts-ard-base-term ts-ard-width ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-sampler-row-base-numerical-value ts-aw-times-sixteen (:e integerp) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-aw-addr-p (pc head col inner env)
 (and (member-equal pc '(42 43 45 48 50 51 52)) (ts-factor-clock-p pc (ts-aw-slot pc) env)
       (ts-aw-coord-p (ts-aw-site pc) head col inner env)))
(local (defthmd ts-aw-addr-checks
 (implies (member-equal pc '(42 43 45 48 50 51 52)) (equal (svex-eval (ts-aw-addr-port pc t) env) (svex-eval (ts-aw-addr-port pc nil) env)))
 :hints (("Goal" :use (ts-aw-address-42 ts-aw-address-43 ts-aw-address-45 ts-aw-address-48 ts-aw-address-50 ts-aw-address-51 ts-aw-address-52)
 :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-aw-addr-guard-on
 (implies (ts-aw-addr-p pc head col inner env) (equal (svex-eval (ts-aw-addr-guard pc) env) 1))
 :hints (("Goal" :use ((:instance ts-aw-cursor-value (age (ts-aw-slot pc))))
    :in-theory (union-theories '(ts-aw-addr-p ts-aw-addr-guard ts-aw-coord-p ts-ard-coordinates-p ts-aw-slot ts-aw-site
    ts-product-clock-defined-size-makes-the-test-true ts-aw-eval-bitand m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons
    (:e ts-ard-component-p) (:e ts-ard-grid-p) (:e natp) (:e integerp) (:e 4vec-bitand) (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-writer-bank (member-equal (ts-ard-bank (ts-aw-site pc)) *ts-aw-banks*) :hints (("Goal" :in-theory (enable ts-aw-site ts-ard-bank)))))
(defthmd ts-aw-the-seven-physical-attention-stores-address-the-scheduled-memory-word
 (let* ((site (ts-aw-site pc)) (bank (ts-ard-bank site)))
 (implies (and (ts-aw-addr-p pc head col inner env) (member-equal plane (ts-ard-planes bank)))
   (equal (svex-eval (ts-aw-base bank plane) env) (* (ts-ard-width bank) (ts-ard-index site head col inner)))))
 :hints (("Goal" :use (ts-aw-addr-checks ts-aw-addr-guard-on (:instance ts-aw-base-value (site (ts-aw-site pc)))
     (:instance ts-aw-planes-share-controls (bank (ts-ard-bank (ts-aw-site pc))))) :in-theory (union-theories
     '(ts-aw-select-true ts-aw-addr-port ts-aw-addr-p ts-aw-writer-bank) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-aw-plane-width (v plane) (if v (if (eql plane 0) 32 24) (if (eql plane 2) 8 16)))
(defun ts-aw-plane-shift (v plane) (* (if v 32 16) (nfix plane)))
(defun ts-aw-write-word (v plane)
 (svex-rewrite-top (ts-row-pack-bits (ts-aw-data (if v :att :score) plane))))
(defun ts-aw-mac-port (v plane actual)
 (ts-qd-selected (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) 7) (ts-head-clock-sized 64 (ts-mp-mac nil))))
  (if actual (ts-aw-write-word v plane) (svex-call 'partsel (list (ts-aw-plane-shift v plane) (ts-aw-plane-width v plane) (ts-mp-mac nil))))))
(ts-factor-compare (ts-aw-mac-port nil 0 t) (ts-aw-mac-port nil 0 nil) ts-aw-key-mac-plane-0)
(ts-factor-compare (ts-aw-mac-port nil 1 t) (ts-aw-mac-port nil 1 nil) ts-aw-key-mac-plane-1)
(ts-factor-compare (ts-aw-mac-port nil 2 t) (ts-aw-mac-port nil 2 nil) ts-aw-key-mac-plane-2)
(ts-factor-compare (ts-aw-mac-port t 0 t) (ts-aw-mac-port t 0 nil) ts-aw-value-mac-plane-0)
(ts-factor-compare (ts-aw-mac-port t 1 t) (ts-aw-mac-port t 1 nil) ts-aw-value-mac-plane-1)
(local (defthmd ts-aw-mac-checks
 (implies (and (booleanp v) (member-equal plane (ts-ard-planes (if v :att :score))))
   (equal (svex-eval (ts-aw-mac-port v plane t) env) (svex-eval (ts-aw-mac-port v plane nil) env)))
 :hints (("Goal" :use (ts-aw-key-mac-plane-0 ts-aw-key-mac-plane-1 ts-aw-key-mac-plane-2 ts-aw-value-mac-plane-0 ts-aw-value-mac-plane-1)
  :cases (v) :in-theory (union-theories '(booleanp (:e ts-ard-planes) member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-mac-on
 (implies (and (ts-factor-clock-p (ts-krd-pc v) 7 env) (unsigned-byte-p 64 (svex-eval (ts-mp-mac nil) env)))
   (equal (svex-eval (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) 7) (ts-head-clock-sized 64 (ts-mp-mac nil)))) env) 1))
 :hints (("Goal" :use ((:instance ts-aw-cursor-value (pc (ts-krd-pc v)) (age 7)))
   :in-theory (union-theories '(ts-krd-pc ts-product-clock-defined-size-makes-the-test-true ts-aw-eval-bitand
    m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp)
    (:e endp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(defthmd ts-aw-every-physical-score-and-attention-data-input-bit-carries-the-corresponding-mac-bit
 (implies (and (booleanp v) (member-equal plane (ts-ard-planes (if v :att :score)))
   (ts-factor-clock-p (ts-krd-pc v) 7 env) (unsigned-byte-p 64 (svex-eval (ts-mp-mac nil) env)))
   (equal (svex-eval (ts-aw-write-word v plane) env)
      (loghead (ts-aw-plane-width v plane) (logtail (ts-aw-plane-shift v plane) (svex-eval (ts-mp-mac nil) env)))))
 :hints (("Goal" :use (ts-aw-mac-checks ts-aw-mac-on) :cases (v) :in-theory (union-theories '(ts-aw-mac-port ts-aw-select-true ts-aw-eval-slice
   ts-aw-plane-width ts-aw-plane-shift booleanp (:e ts-ard-planes) member-equal endp car-cons cdr-cons acl2::unsigned-byte-p-forward
   (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e binary-*) (:e nfix) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-aw-row-widens (implies (unsigned-byte-p 3 x) (unsigned-byte-p 10 x))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-aw-dot-controls
 (implies (ts-aw-addr-p (ts-krd-pc v) head col inner env)
   (and (ts-qa-clock-p env) (ts-aw-write-p (if v :att :score) env) (ts-factor-clock-p (ts-krd-pc v) 7 env)))
 :hints (("Goal" :cases (v) :in-theory (union-theories '(ts-aw-addr-p ts-aw-coord-p ts-ard-coordinates-p ts-qa-clock-p ts-aw-write-p
   ts-factor-clock-p ts-krd-pc ts-aw-row-widens (:e ts-aw-slot) (:e ts-aw-site) (:e ts-aw-fast) (:e ts-aw-slow)
    (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aw-result-size (unsigned-byte-p 64 (ts-asum-value v head col inner ell prior))
 :hints (("Goal" :in-theory (enable ts-asum-value)))))
(local (defthmd ts-aw-dot-boolean (implies (ts-asum-window-p v head col inner ell pins prior) (booleanp v))
 :hints (("Goal" :in-theory (union-theories '(ts-asum-window-p ts-adp-read-p) (theory 'minimal-theory))))))
(defthmd ts-aw-both-attention-dot-products-drive-the-original-three-word-result-address-and-strobe-onto-all-physical-write-ports
 (let* ((pc (ts-krd-pc v)) (site (ts-aw-site pc)) (bank (if v :att :score)) (env (ts-mp-env-at 7 pins prior)))
 (implies (and (ts-asum-window-p v head col inner ell pins prior) (ts-aw-addr-p pc head col inner env) (member-equal plane (ts-ard-planes bank)))
   (and (equal (svex-eval (ts-aw-enable bank plane) env) 1)
        (equal (svex-eval (ts-aw-base bank plane) env) (* (ts-ard-width bank) (ts-ard-index site head col inner)))
        (equal (svex-eval (ts-aw-write-word v plane) env)
               (loghead (ts-aw-plane-width v plane) (logtail (ts-aw-plane-shift v plane) (ts-asum-value v head col inner ell prior)))))))
 :hints (("Goal" :cases (v) :use (ts-aw-dot-boolean ts-aw-result-size ts-asum-the-complete-attention-dot-product-step-at-store-uses-all-three-original-words
        (:instance ts-aw-dot-controls (env (ts-mp-env-at 7 pins prior)))
        (:instance ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks (bank (if v :att :score)) (env (ts-mp-env-at 7 pins prior)))
        (:instance ts-aw-the-seven-physical-attention-stores-address-the-scheduled-memory-word (pc (ts-krd-pc v)) (env (ts-mp-env-at 7 pins prior)))
        (:instance ts-aw-every-physical-score-and-attention-data-input-bit-carries-the-corresponding-mac-bit (env (ts-mp-env-at 7 pins prior))))
    :in-theory (union-theories '(ts-krd-pc booleanp (:e ts-aw-site) (:e ts-ard-bank) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
