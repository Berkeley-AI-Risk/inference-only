; Check both physical quotient write ports and frame every other attention row.
(in-package "SV")
(include-book "fitted-trained-attention-normalization-division" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vnw-store-guard ()
 (m5d-vg-all (list (ts-factor-cursor 52 127) (m5d-vg-test '=== (ts-slow-field nil :valid nil) 1)
          (m5d-vg-test '=== (ts-div-flag t nil) 0) (ts-head-clock-sized 64 (ts-qd-answer nil)))))
(defun ts-vnw-slice (plane)
 (svex-call 'partsel (list (ts-aw-plane-shift t plane) (ts-aw-plane-width t plane) (ts-qd-answer nil))))
(defun ts-vnw-store-port (plane actual)
 (ts-qd-selected (ts-vnw-store-guard) (if actual (ts-aw-write-word t plane) (ts-vnw-slice plane))))
(ts-factor-compare (ts-vnw-store-port 0 t) (ts-vnw-store-port 0 nil) ts-vnw-store-0)
(ts-factor-compare (ts-vnw-store-port 1 t) (ts-vnw-store-port 1 nil) ts-vnw-store-1)
(local (defthmd ts-vnw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-vnw-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-vnw-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-vnw-known-equality m5d-vg-all ts-vnw-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vnw-retire-guard-value
 (implies (and (ts-vnd-retire-p env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env))) (equal (svex-eval (ts-vnw-store-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-vnw-store-guard ts-vnd-retire-p ts-vnw-cursor-value ts-vnw-known-equality
    ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-vnw-eval-bitand ts-row-eval-of-integer member-equal (:e 4vec-bitand)
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnw-checked-store
 (implies (member-equal plane '(0 1)) (equal (svex-eval (ts-vnw-store-port plane t) env) (svex-eval (ts-vnw-store-port plane nil) env)))
 :hints (("Goal" :use (ts-vnw-store-0 ts-vnw-store-1)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-vnw-both-attention-ram-planes-receive-the-rounded-quotient-bits
 (let ((word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-vnd-retire-p env) (unsigned-byte-p 64 word) (member-equal plane '(0 1)))
  (equal (svex-eval (ts-row-pack-bits (ts-aw-data :att plane)) env)
         (loghead (ts-aw-plane-width t plane) (logtail (ts-aw-plane-shift t plane) word)))))
 :hints (("Goal" :use (ts-vnw-checked-store ts-vnw-retire-guard-value
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-vnw-store-guard)) (rhs (ts-aw-write-word t plane)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-vnw-store-guard)) (rhs (ts-vnw-slice plane))))
  :in-theory (union-theories '(ts-vnw-store-port ts-vnw-slice ts-qd-selected ts-aw-write-word svex-rewrite-top-correct ts-draw-known-slice-is-loghead-of-logtail
       acl2::unsigned-byte-p-forward ts-aw-plane-width ts-aw-plane-shift member-equal car-cons cdr-cons (:e binary-*) (:e nfix) (:e natp)
       (:e posp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (fgl::def-fgl-thm ts-vnw-pack-attention
 (equal (ts-ard-pack :att (4vec-concat 32 a 0) (4vec-concat 32 b 0) 0) (ts-ard-pack :att a b 0))))
(local (defthmd ts-vnw-whole-word
 (equal (ts-ard-word :att probe st) (ts-ard-pack :att (ts-awr-word :att 0 probe st) (ts-awr-word :att 1 probe st) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-ard-word ts-awr-word ts-vnw-pack-attention (:e ts-ard-width) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vnw-physical-enable
 (implies (and (equal pc 52) (member-equal plane '(0 1)) (ts-qa-clock-p env) (ts-factor-clock-p pc age env))
  (equal (svex-eval (ts-aw-enable :att plane) env) (if (and (equal pc 52) (equal age 127)) 1 0)))
 :hints (("Goal" :use ((:instance ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks (bank :att)))
   :in-theory (union-theories '(ts-factor-clock-p ts-aw-write-p member-equal (:e ts-ard-planes) (:e ts-aw-fast) (:e ts-aw-slow)
     (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vnw-before-the-quotient-store-all-512-attention-words-are-preserved
 (let ((env (ts-qn-env pin prior)))
 (implies (and (equal pc 52) (not (and (equal pc 52) (equal age 127))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-row-state-after prior pin)) (ts-ard-word :att probe prior))))
 :hints (("Goal" :use ((:instance ts-vnw-physical-enable (plane 0) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 0) (bank :att))
     (:instance ts-vnw-physical-enable (plane 1) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 1) (bank :att)))
  :in-theory (union-theories '(ts-vnw-whole-word ts-awr-row-p (:e member-equal) (:e ts-ard-planes) (:e ts-ard-wide) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vnw-address-size
 (implies (ts-aw-addr-p 52 head col 0 env) (unsigned-byte-p 9 (ts-ard-index :normalize head col 0)))
 :hints (("Goal" :in-theory (e/d (ts-aw-addr-p ts-aw-coord-p ts-ard-coordinates-p ts-ard-index unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p)
   (logapp ts-factor-clock-p svex-eval))))))

(local (defthmd ts-vnw-store-plane
 (let* ((env (ts-qn-env pin prior)) (row (ts-ard-index :normalize head col 0)) (word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-vnd-retire-p env) (ts-aw-addr-p 52 head col 0 env) (unsigned-byte-p 64 word)
               (member-equal plane '(0 1)) (unsigned-byte-p 9 probe))
  (equal (ts-awr-word :att plane probe (ts-row-state-after prior pin))
    (if (equal probe row) (4vec-concat 32 (loghead (ts-aw-plane-width t plane) (logtail (ts-aw-plane-shift t plane) word)) 0) (ts-awr-word :att plane probe prior)))))
 :hints (("Goal" :use ((:instance ts-vnw-both-attention-ram-planes-receive-the-rounded-quotient-bits (env (ts-qn-env pin prior)))
    (:instance ts-vnw-physical-enable (pc 52) (age 127) (env (ts-qn-env pin prior)))
    (:instance ts-vnw-address-size (env (ts-qn-env pin prior)))
    (:instance ts-aw-the-seven-physical-attention-stores-address-the-scheduled-memory-word (pc 52) (inner 0) (env (ts-qn-env pin prior)))
    (:instance ts-awr-an-enabled-write-replaces-only-one-word-of-the-selected-physical-ram-plane (bank :att) (row (ts-ard-index :normalize head col 0))))
   :in-theory (union-theories '(ts-vnd-retire-p ts-awr-row-p (:e ts-ard-width) (:e ts-aw-site) (:e ts-ard-bank) (:e ts-ard-planes)
     (:e ts-ard-wide) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-vnw-reassemble
 (implies (integerp x)
 (equal (ts-ard-pack :att (4vec-concat 32 (loghead 32 (logtail 0 x)) 0) (4vec-concat 32 (loghead 24 (logtail 32 x)) 0)
                   0) (loghead 56 x))) :rule-classes nil))
(defthmd ts-vnw-the-rounded-quotient-replaces-exactly-the-addressed-fifty-six-bit-attention-word
 (let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-vnd-retire-p env) (ts-aw-addr-p 52 head col 0 env)
               (unsigned-byte-p 64 word) (unsigned-byte-p 9 probe))
    (equal (ts-ard-word :att probe (ts-row-state-after prior pin))
       (if (equal probe (ts-ard-index :normalize head col 0)) (loghead 56 word) (ts-ard-word :att probe prior)))))
 :hints (("Goal" :cases ((equal probe (ts-ard-index :normalize head col 0)))
  :use ((:instance ts-vnw-store-plane (plane 0)) (:instance ts-vnw-store-plane (plane 1))
       (:instance ts-vnw-reassemble (x (svex-eval (ts-qd-answer nil) (ts-qn-env pin prior)))))
  :in-theory (union-theories '(ts-vnw-whole-word ts-aw-plane-width ts-aw-plane-shift acl2::unsigned-byte-p-forward (:e member-equal)
     (:e binary-*) (:e nfix) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-vnw-the-defined-saved-sum-register-supplies-the-divider-mux-bit
 (implies (unsigned-byte-p 48 (ts-ff-frame-sum prior))
    (unsigned-byte-p 1 (svex-eval (ts-vnd-saved-low) (ts-qn-env pin prior))))
 :hints (("Goal" :use ((:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p pin))
   (:instance ts-rng-width-on-an-integer (width 1) (form (ts-rms-ss t nil)) (env (ts-qn-env pin prior)))
   (:instance bitops::unsigned-byte-p-of-loghead (acl2::size 1) (acl2::size1 1) (acl2::i (ts-ff-frame-sum prior))))
  :in-theory (union-theories '(ts-vnd-saved-low acl2::unsigned-byte-p-forward
     (:e nfix) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-vnw-the-original-weighted-value-and-head-sum-determine-the-physical-quotient-store
 (let* ((start (ts-pr-fetch-state read hold prior))
        (last (ts-vnd-retiring issue digits terminal held start))
        (raw (ts-ard-word :att row prior))
        (den (ts-ahead-word :sum 40 (logtail 3 row) prior))
        (env (ts-qn-env store last)))
  (implies (and (ts-ard-read-p :normalize 52 row 0 0 read hold prior) (ts-hraw-read-p 52 row read hold prior)
       (unsigned-byte-p 56 raw) (unsigned-byte-p 38 den) (posp den)
       (unsigned-byte-p 48 (ts-ff-frame-sum start))
       (ts-vnd-window-p issue digits terminal held store start) (ts-qa-clock-p env)
       (ts-aw-addr-p 52 row 0 0 env) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-row-state-after last store))
      (if (equal probe row) (loghead 56 (s14-div-result-word (loghead 64 (logext 56 raw)) den))
          (ts-ard-word :att probe last)))))
 :hints (("Goal" :use (
   (:instance ts-vnd-the-two-fetch-clocks-deliver-the-original-attention-word-and-the-corresponding-head-sum (r read) (h hold))
   (:instance ts-vnd-the-divider-word-is-the-sign-extension-of-the-attention-bus (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
   (:instance ts-vnw-the-defined-saved-sum-register-supplies-the-divider-mux-bit (pin issue) (prior (ts-pr-fetch-state read hold prior)))
   (:instance bitops::unsigned-byte-p-incr (acl2::a 38) (acl2::b 40) (acl2::x (ts-ahead-word :sum 40 (logtail 3 row) prior)))
   (:instance ts-vnd-the-divider-holds-the-rounded-attention-quotient-at-the-store (prior (ts-pr-fetch-state read hold prior)))
   (:instance ts-vnw-the-rounded-quotient-replaces-exactly-the-addressed-fifty-six-bit-attention-word
     (head row) (col 0) (pin store) (prior (ts-vnd-retiring issue digits terminal held (ts-pr-fetch-state read hold prior)))))
   :in-theory (union-theories '(ts-vnd-window-p ts-vnd-retiring ts-vnd-operands-p ts-vnd-raw-numerator ts-vnd-denominator
        ts-qn-held-result ts-qn-env ts-factor-rising-env ts-pr-fetch-state ts-ard-index
        acl2::unsigned-byte-p-forward (:e ts-ard-component-p) (:e ts-ard-grid-p) (:e natp) (:e posp) (:e <) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-vnw-a-normalization-clock-preserves-each-original-head-denominator
 (let ((env (ts-qn-env pin prior)))
  (implies (and (ts-factor-clock-p 52 age env) (ts-qa-clock-p env)
                (ts-qn-bits-p pin) (unsigned-byte-p 4 head))
   (equal (ts-ahead-word :sum 40 head (ts-row-state-after prior pin))
          (ts-ahead-word :sum 40 head prior))))
 :hints (("Goal" :use ((:instance ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
        (bank :sum) (n 40) (probe head)))
  :in-theory (union-theories '(ts-factor-clock-p ts-ahead-write-p member-equal
      (:e unsigned-byte-p) (:e ts-ahead-width) (:e ts-ahead-writers) (:e natp) (:e <)
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
