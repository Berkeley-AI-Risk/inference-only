; Retain the original 16-bit cache page through intervening clocks and supply it at the first-layer attention multiply.
(in-package "SV")
(include-book "fitted-trained-attention-cache-to-multipliers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-kpage-mask (bank) (if bank '(39) '(38)))
(defun ts-kpage-away (v) (m5d-vg-all (list (ts-head-clock-sized 8 (ts-launch-observe :pc)) (m5d-vg-test '=== (ts-gm-sites (ts-kpage-mask v)) 0))))
(defun ts-kpage-held-port (v b actual)
 (ts-qd-selected (ts-kpage-away v) (if actual (ts-kcell-enable v b) 0)))
(ts-factor-compare (ts-kpage-held-port nil 0 t) (ts-kpage-held-port nil 0 nil) ts-kpage-key-hold-0)
(ts-factor-compare (ts-kpage-held-port nil 1 t) (ts-kpage-held-port nil 1 nil) ts-kpage-key-hold-1)
(ts-factor-compare (ts-kpage-held-port t 0 t) (ts-kpage-held-port t 0 nil) ts-kpage-value-hold-0)
(ts-factor-compare (ts-kpage-held-port t 1 t) (ts-kpage-held-port t 1 nil) ts-kpage-value-hold-1)

(local (fgl::def-fgl-thm ts-kpage-index-bits
 (let* ((ell (loghead 3 ell)) (col (loghead 7 col)) (pos (loghead 7 pos)) (head (loghead 3 head)) (inner (loghead 3 inner))
        (row (ts-krd-row head inner)) (addr (ts-kport-index ell col row)))
  (and (unsigned-byte-p 5 row) (unsigned-byte-p 14 addr) (equal (loghead 5 addr) row)
       (equal (ts-kwalk-page-p (ts-krd-bank ell) addr ell pos) (equal col pos)))) :rule-classes nil))
(local (defthmd ts-kpage-index
 (let* ((row (ts-krd-row head inner)) (addr (ts-kport-index ell col row)))
 (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (and (unsigned-byte-p 5 row) (unsigned-byte-p 14 addr) (equal (loghead 5 addr) row)
       (equal (ts-kwalk-page-p (ts-krd-bank ell) addr ell pos) (equal col pos)))))
 :hints (("Goal" :use (ts-kpage-index-bits) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-kpage-chunk
 (implies (and (posp n) (natp word))
    (equal (4vec-concat (1- n) (loghead (1- n) word) (4vec-part-select (1- n) 1 word)) (loghead n word)))
 :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
    2vec-p 2vec->val posp natp bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
   (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-kpage-bank-binary (bitp (ts-krd-bank ell)) :hints (("Goal" :in-theory (enable ts-krd-bank bitp)))))
(local (defthmd ts-kpage-prefix
 (let* ((row (ts-krd-row head inner)) (addr (ts-kport-index ell col row)) (b (ts-krd-bank ell))
     (word (ts-fr-word (if v :v :k) row prior)))
 (implies (and (ts-kwalk-entry-p ell pos limit pins prior) (ts-kwalk-binary-sources-p 64 prior) (natp n) (<= n 16)
    (unsigned-byte-p 40 word) (booleanp v) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-source v b addr n (ts-mp-state-at 512 pins prior))
    (if (equal col pos) (loghead n word) (ts-kbus-source v b addr n prior)))))
 :hints (("Goal" :induct (ts-kbus-source v (ts-krd-bank ell) (ts-kport-index ell col (ts-krd-row head inner)) n prior)
   :in-theory (union-theories '((:induction ts-kbus-source) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-kpage-index
    (:instance ts-kwalk-the-512-clocks-copy-all-original-key-and-value-rows-and-preserve-every-other-cache-bit
        (b (ts-krd-bank ell)) (p (1- n)) (probe (ts-kport-index ell col (ts-krd-row head inner)))))
    :in-theory (union-theories '(ts-kbus-source ts-kpage-chunk ts-kwalk-entry-p ts-rwalk-domain ts-kpage-bank-binary
        acl2::unsigned-byte-p-forward natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-kbus-source natp zp bitops::loghead-of-0-i (:e zp) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-kpage-the-complete-copy-refreshes-the-current-position-and-retains-earlier-cache-words
 (let ((word (ts-fr-word (if v :v :k) (ts-krd-row head inner) prior)))
 (implies (and (ts-kwalk-entry-p ell pos limit pins prior) (ts-kwalk-binary-sources-p 64 prior) (unsigned-byte-p 40 word)
      (booleanp v) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 512 pins prior))
    (if (equal col pos) (loghead 16 word) (ts-kbus-original v head col inner ell prior)))))
 :hints (("Goal" :use ((:instance ts-kpage-prefix (n 16))) :in-theory (union-theories '(ts-kbus-original (:e natp) (:e <)) (theory 'minimal-theory)))))
(local (defthmd ts-kpage-loghead-natural
 (natp (loghead 40 x))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead (size 40) (size1 40) (i x)))
   :in-theory (e/d (unsigned-byte-p integer-range-p natp) (loghead))))))
(local (defthmd ts-kpage-model-numeric
 (natp (ts-kwalk-model-word bank row pos ram tape))
 :hints (("Goal" :in-theory (union-theories '(ts-kwalk-model-word ts-kpage-loghead-natural) (theory 'minimal-theory))))))
(local (defthmd ts-kpage-tape-prefix
 (let* ((row (ts-krd-row head inner)) (addr (ts-kport-index 0 col row)) (word (ts-kwalk-model-word (if v :v :k) row pos ram tape)))
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (natp n) (<= n 16) (booleanp v)
    (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-source v 0 addr n (ts-mp-state-at 109976 pins prior))
    (if (equal col pos) (loghead n word) (ts-kbus-source v 0 addr n (ts-mp-state-at 109464 pins prior))))))
 :hints (("Goal" :induct (ts-kbus-source v 0 (ts-kport-index 0 col (ts-krd-row head inner)) n prior)
   :in-theory (union-theories '((:induction ts-kbus-source) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-kpage-index (ell 0))
    (:instance ts-kwalk-the-original-tape-fills-the-first-layer-cache-and-reaches-attention-after-109976-clocks
      (b 0) (p (1- n)) (probe (ts-kport-index 0 col (ts-krd-row head inner)))))
    :in-theory (union-theories '(ts-kbus-source ts-kpage-chunk ts-kwalk-tape-entry-p ts-kpage-model-numeric
       (:e ts-krd-bank) (:e unsigned-byte-p) (:e bitp) natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-kbus-source natp zp bitops::loghead-of-0-i (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-kpage-the-first-attention-entry-contains-the-original-trained-key-or-value-for-each-head
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (booleanp v)
    (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head col inner 0 (ts-mp-state-at 109976 pins prior))
    (if (equal col pos) (loghead 16 (ts-kwalk-model-word (if v :v :k) (ts-krd-row head inner) pos ram tape))
          (ts-kbus-original v head col inner 0 (ts-mp-state-at 109464 pins prior)))))
 :hints (("Goal" :use ((:instance ts-kpage-tape-prefix (n 16)))
   :in-theory (union-theories '(ts-kbus-original (:e ts-krd-bank) (:e natp) (:e <)) (theory 'minimal-theory)))))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kpage-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-kpage-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-kpage-known-equality ts-kpage-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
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
(local (defthmd ts-kpage-guard-on
 (implies (and (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env)) (not (equal (svex-eval (ts-launch-observe :pc) env) (if v 39 38))))
   (equal (svex-eval (ts-kpage-away v) env) 1))
 :hints (("Goal" :cases (v) :in-theory (union-theories '(ts-kpage-away ts-kpage-mask ts-kpage-sites-equality ts-kpage-known-equality ts-kpage-eval-bitand
     ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e integer-listp)
     (:e integerp) (:e natp) (:e car) (:e cdr) (:e endp) (:e consp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kpage-port-checks
 (implies (and (booleanp v) (bitp b)) (equal (svex-eval (ts-kpage-held-port v b t) env) (svex-eval (ts-kpage-held-port v b nil) env)))
 :hints (("Goal" :use (ts-kpage-key-hold-0 ts-kpage-key-hold-1 ts-kpage-value-hold-0 ts-kpage-value-hold-1)
   :cases (v (equal b 0)) :in-theory (union-theories '(booleanp bitp (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kpage-disabled
 (implies (and (booleanp v) (bitp b) (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env)) (not (equal (svex-eval (ts-launch-observe :pc) env) (if v 39 38))))
  (equal (svex-eval (ts-kcell-enable v b) env) 0))
 :hints (("Goal" :use (ts-kpage-guard-on ts-kpage-port-checks)
    :in-theory (union-theories '(ts-kpage-held-port ts-kpage-select-true ts-row-eval-of-integer (:e integerp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kpage-a-clock-outside-the-copy-instruction-holds-every-bit-of-that-cache
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env pin prior))))
  (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 8 pc) (not (equal pc (if v 39 38)))
     (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin)) (ts-kcell-bit v b p probe prior))))
 :hints (("Goal" :use ((:instance ts-kpage-disabled (env (ts-qn-env pin prior)))
       (:instance ts-kcell-the-next-cache-plane-is-the-one-bit-write-at-the-common-address (env (ts-qn-env pin prior))))
   :in-theory (union-theories '(ts-kcell-bit ts-kpage-before ts-kpage-after ts-kpage-framed-probe (:e equal) (:e bitp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-kpage-away-p (v pc) (and (unsigned-byte-p 8 pc) (not (equal pc (if v 39 38)))))
(defun ts-kpage-span-p (v n pins prior)
 (if (zp n) t (let ((i (1- n)))
  (and (ts-qn-bits-p (nth i pins))
    (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior)))
    (ts-kpage-span-p v i pins prior)))))
(local (defun ts-kpage-count (n) (if (zp n) 0 (1+ (ts-kpage-count (1- n))))))
(local (defthmd ts-kpage-bit-stays
 (implies (and (ts-kpage-span-p v n pins prior) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
  (equal (ts-kcell-bit v b p probe (ts-mp-state-at n pins prior)) (ts-kcell-bit v b p probe prior)))
 :hints (("Goal" :induct (ts-kpage-count n)
   :in-theory (union-theories '((:induction ts-kpage-count) ts-kpage-span-p ts-mp-state-at zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-kpage-a-clock-outside-the-copy-instruction-holds-every-bit-of-that-cache
      (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-kpage-span-p ts-kpage-away-p ts-mp-state-at ts-mp-env-at zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kpage-stays
 (implies (and (ts-kpage-span-p v n pins prior) (booleanp v) (bitp b) (natp count) (<= count 16) (unsigned-byte-p 14 addr))
  (equal (ts-kbus-source v b addr count (ts-mp-state-at n pins prior)) (ts-kbus-source v b addr count prior)))
 :hints (("Goal" :induct (ts-kpage-count count)
   :in-theory (union-theories '((:induction ts-kpage-count) ts-kbus-source natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-kpage-bit-stays (p (1- count)) (probe addr)))
    :in-theory (union-theories '(ts-kbus-source natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
 (implies (and (ts-kpage-span-p v n pins prior) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at n pins prior)) (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kpage-stays (count 16) (b (ts-krd-bank ell)) (addr (ts-kport-index ell col (ts-krd-row head inner)))))
  :in-theory (union-theories '(ts-kbus-original ts-kpage-bank-binary ts-kport-index unsigned-byte-p-of-logapp unsigned-byte-p-of-loghead
    (:e natp) (:e <) (:e integerp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-kpage-reference (v head col inner pos ram tape pins prior)
 (if (equal col pos) (loghead 16 (ts-kwalk-model-word (if v :v :k) (ts-krd-row head inner) pos ram tape))
   (ts-kbus-original v head col inner 0 (ts-mp-state-at 109464 pins prior))))
(local (defthmd ts-kpage-typed-current (unsigned-byte-p 16 (loghead 16 x))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-kpage-reference-binary
 (implies (implies (not (equal col pos)) (unsigned-byte-p 16 (ts-kbus-original v head col inner 0 (ts-mp-state-at 109464 pins prior))))
    (unsigned-byte-p 16 (ts-kpage-reference v head col inner pos ram tape pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-kpage-reference ts-kpage-typed-current) (theory 'minimal-theory))))))
(local (defthmd ts-kpage-before-read
 (let* ((start (ts-mp-state-at 109976 pins prior)) (tail (nthcdr 109976 pins)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (booleanp v) (unsigned-byte-p 7 col)
        (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (ts-kpage-span-p v n tail start))
   (equal (ts-kbus-original v head col inner 0 (ts-mp-state-at n tail start)) (ts-kpage-reference v head col inner pos ram tape pins prior))))
 :hints (("Goal" :use (ts-kpage-the-first-attention-entry-contains-the-original-trained-key-or-value-for-each-head
   (:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
    (ell 0) (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior))))
   :in-theory (union-theories '(ts-kpage-reference) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kpage-the-issued-first-layer-cache-factor-comes-from-the-original-token-history
 (let* ((start (ts-mp-state-at 109976 pins prior)) (tail (nthcdr 109976 pins))
     (at-read (ts-mp-state-at n tail start)) (packet (nthcdr n tail))
     (r (nth 0 packet)) (h (nth 1 packet)) (issue (nth 2 packet))
     (before (ts-row-state-after (ts-row-state-after at-read r) h))
     (env (ts-qn-env issue before)) (word (ts-kpage-reference v head col inner pos ram tape pins prior)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (natp n) (ts-kpage-span-p v n tail start)
      (ts-kbus-read-p v head col inner 0 r h at-read) (ts-qn-bits-p issue) (ts-factor-clock-p (ts-krd-pc v) 2 env)
      (booleanp high) (booleanp v) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner)
      (implies (not (equal col pos)) (unsigned-byte-p 16 (ts-kbus-original v head col inner 0 (ts-mp-state-at 109464 pins prior)))))
    (equal (svex-eval (ts-factor-dsp high nil nil) (ts-factor-rising-env issue (nth 3 packet) before))
      (loghead 36 (logext 16 word)))))
 :hints (("Goal" :use (ts-kpage-before-read ts-kpage-reference-binary
   (:instance ts-kbus-the-multiplier-captures-the-original-key-or-value-for-this-attention-head-and-position
    (ell 0) (prior (ts-mp-state-at n (nthcdr 109976 pins) (ts-mp-state-at 109976 pins prior)))
    (r (nth 0 (nthcdr n (nthcdr 109976 pins)))) (h (nth 1 (nthcdr n (nthcdr 109976 pins))))
    (issue (nth 2 (nthcdr n (nthcdr 109976 pins)))) (next (nth 3 (nthcdr n (nthcdr 109976 pins))))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
