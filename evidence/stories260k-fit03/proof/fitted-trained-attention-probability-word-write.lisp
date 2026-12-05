; The fitted score difference and exponential lookup write the addressed probability word and preserve all other words.
(in-package "SV")
(include-book "fitted-trained-attention-exponential-from-original-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(local (defthmd ts-elu-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-elu-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-elu-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-elu-known-equality m5d-vg-all ts-elu-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-pw-source () (ts-head-score-word-form "head_score" 40))
(defun ts-pw-data (plane) (ts-row-pack-bits (ts-aw-data :prob plane)))
(defun ts-pw-part (plane) (svex-call 'partsel (list (* 16 (nfix plane)) 16 (ts-pw-source))))
(defun ts-pw-guard () (m5d-vg-all (list (ts-factor-cursor 48 7) (ts-head-clock-sized 40 (ts-pw-source)))))
(defun ts-pw-port (plane actual) (ts-qd-selected (ts-pw-guard) (if actual (ts-pw-data plane) (ts-pw-part plane))))
(ts-factor-compare (ts-pw-port 0 t) (ts-pw-port 0 nil) ts-pw-probability-low-plane)
(ts-factor-compare (ts-pw-port 1 t) (ts-pw-port 1 nil) ts-pw-probability-high-plane)

(local (defthmd ts-pw-data-pair
 (implies (member-equal plane '(0 1)) (equal (svex-eval (ts-pw-port plane t) env) (svex-eval (ts-pw-port plane nil) env)))
 :hints (("Goal" :use (ts-pw-probability-low-plane ts-pw-probability-high-plane)
 :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pw-guard-on
 (implies (and (ts-factor-clock-p 48 7 env) (unsigned-byte-p 40 (svex-eval (ts-pw-source) env))) (equal (svex-eval (ts-pw-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-pw-guard ts-elu-cursor-value ts-product-clock-defined-size-makes-the-test-true
   ts-elu-eval-bitand m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e natp) (:e integerp)
   (:e car) (:e cdr) (:e consp) (:e endp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pw-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
  (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (defthmd ts-pw-plane-data
 (let ((word (svex-eval (ts-pw-source) env)))
 (implies (and (member-equal plane '(0 1)) (ts-factor-clock-p 48 7 env) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-pw-data plane) env) (loghead 16 (logtail (* 16 (nfix plane)) word)))))
 :hints (("Goal" :use (ts-pw-data-pair ts-pw-guard-on
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-pw-guard)) (rhs (ts-pw-data plane)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-pw-guard)) (rhs (ts-pw-part plane))))
  :in-theory (union-theories '(ts-pw-port ts-pw-part ts-qd-selected ts-pw-slice acl2::unsigned-byte-p-forward
   member-equal car-cons cdr-cons (:e natp) (:e binary-*) (:e nfix) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pw-enable
 (implies (and (member-equal pc '(47 48 49)) (member-equal plane '(0 1)) (ts-qa-clock-p env) (ts-factor-clock-p pc age env))
  (equal (svex-eval (ts-aw-enable :prob plane) env) (if (and (equal pc 48) (equal age 7)) 1 0)))
 :hints (("Goal" :use ((:instance ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks (bank :prob)))
   :in-theory (union-theories '(ts-factor-clock-p ts-aw-write-p member-equal (:e ts-ard-planes) (:e ts-aw-fast) (:e ts-aw-slow)
     (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pw-select-is-framed
 (implies (natp offset) (equal (4vec-concat 16 (4vec-part-select offset 16 val) 0) (4vec-part-select offset 16 val)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-part-select 4vec-zero-ext 4vec-shift-core 4vec-rsh bitops::loghead-of-loghead-1)))))
(local (defthmd ts-pw-natural-offset
 (implies (unsigned-byte-p 10 probe) (natp (* 16 probe)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-pw-whole-word
 (implies (unsigned-byte-p 10 probe)
  (equal (ts-ard-word :prob probe prior)
   (ts-ard-pack :prob (ts-awr-word :prob 0 probe prior) (ts-awr-word :prob 1 probe prior) 0)))
 :hints (("Goal" :use ts-pw-natural-offset :in-theory (union-theories '(ts-ard-word ts-awr-word ts-ard-plane-word ts-pw-select-is-framed
    acl2::unsigned-byte-p-forward (:e ts-ard-width) natp  (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-pw-address
 (implies (ts-aw-addr-p 48 head col 0 env) (unsigned-byte-p 10 (ts-ard-index :probability head col 0)))
 :hints (("Goal" :in-theory (e/d (ts-aw-addr-p ts-aw-coord-p ts-ard-coordinates-p ts-ard-index unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p)
   (logapp ts-factor-clock-p svex-eval))))))
(local (defthmd ts-pw-write-plane
 (let* ((env (ts-qn-env pin prior)) (row (ts-ard-index :probability head col 0)) (word (svex-eval (ts-pw-source) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-aw-addr-p 48 head col 0 env) (unsigned-byte-p 40 word)
               (member-equal plane '(0 1)) (unsigned-byte-p 10 probe))
  (equal (ts-awr-word :prob plane probe (ts-row-state-after prior pin))
    (if (equal probe row) (4vec-concat 16 (loghead 16 (logtail (* 16 (nfix plane)) word)) 0)
      (ts-awr-word :prob plane probe prior)))))
 :hints (("Goal" :use ((:instance ts-pw-plane-data (env (ts-qn-env pin prior)))
    (:instance ts-pw-enable (pc 48) (age 7) (env (ts-qn-env pin prior)))
    (:instance ts-pw-address (env (ts-qn-env pin prior)))
    (:instance ts-aw-the-seven-physical-attention-stores-address-the-scheduled-memory-word (pc 48) (inner 0) (env (ts-qn-env pin prior)))
    (:instance ts-awr-an-enabled-write-replaces-only-one-word-of-the-selected-physical-ram-plane
        (bank :prob) (row (ts-ard-index :probability head col 0))))
  :in-theory (union-theories '(ts-aw-addr-p ts-pw-data ts-awr-row-p (:e member-equal) (:e ts-ard-planes) (:e ts-aw-site) (:e ts-aw-slot)
     (:e ts-ard-bank) (:e ts-ard-wide) (:e ts-ard-width) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-pw-reassemble
 (implies (unsigned-byte-p 31 word)
  (equal (ts-ard-pack :prob (4vec-concat 16 (loghead 16 word) 0) (4vec-concat 16 (loghead 16 (logtail 16 word)) 0) 0) word))
 :rule-classes nil))
(local (defthmd ts-pw-low-zero (implies (integerp x) (equal (logtail 0 x) x))
 :hints (("Goal" :in-theory (enable logtail)))))
(local (defthmd ts-pw-31-is-40 (implies (unsigned-byte-p 31 x) (unsigned-byte-p 40 x))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defthmd ts-pw-the-exponential-store-writes-exactly-one-32-bit-probability-row
 (let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-head-score-word-form "head_score" 40) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-aw-addr-p 48 head col 0 env)
               (unsigned-byte-p 31 word) (unsigned-byte-p 10 probe))
    (equal (ts-ard-word :prob probe (ts-row-state-after prior pin))
      (if (equal probe (logapp 7 col head)) word (ts-ard-word :prob probe prior)))))
 :hints (("Goal" :cases ((equal probe (logapp 7 col head)))
   :use ((:instance ts-pw-write-plane (plane 0)) (:instance ts-pw-write-plane (plane 1))
    (:instance ts-pw-reassemble (word (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env pin prior)))))
   :in-theory (union-theories '(ts-pw-whole-word ts-pw-source ts-pw-31-is-40 ts-pw-low-zero ts-ard-index ts-ard-grid-p
    acl2::unsigned-byte-p-forward (:e member-equal) (:e binary-*) (:e nfix) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-pw-before-the-exponential-store-every-probability-row-retains-its-value
 (let ((env (ts-qn-env pin prior)))
 (implies (and (member-equal pc '(47 48 49)) (not (and (equal pc 48) (equal age 7))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-row-state-after prior pin)) (ts-ard-word :prob probe prior))))
 :hints (("Goal" :use ((:instance ts-pw-enable (plane 0) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 0) (bank :prob))
      (:instance ts-pw-enable (plane 1) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 1) (bank :prob)))
  :in-theory (union-theories '(ts-pw-whole-word ts-awr-row-p (:e member-equal) (:e ts-ard-planes) (:e ts-ard-wide) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-pw-lookup-entry
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior))
 (ts-elu-start-p head col ell pos limit (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use (ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
   ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 8)))
 :in-theory (union-theories '(ts-elu-start-p ts-esub-entry ts-mp-env-at acl2::nth-of-nthcdr acl2::nfix-when-natp
   ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state bitops::unsigned-byte-p-of-loghead ts-esub-original ts-gap-word
   (:e equal) (:e natp) (:e nfix) (:e binary-+)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pw-clock-bounds
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp age) (< age 8))
  (and (unsigned-byte-p 7 age) (unsigned-byte-p 10 head) (<= age 8)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-pw-exponential-clock
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-elu-live-p age head col ell pos limit pin prior) (natp age) (< age 8)
               (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 48 age env) (ts-qa-clock-p env))))
 :hints (("Goal" :use ts-pw-clock-bounds
  :in-theory (union-theories '(ts-elu-live-p ts-elu-slot ts-eprob-point ts-awalk-point ts-body-state ts-factor-clock-p ts-qa-clock-p
   ts-gain-row acl2::cons-equal car-cons cdr-cons (:e unsigned-byte-p) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pw-pin-shift
 (implies (and (natp i) (<= 8 i)) (equal (nth (- i 8) (nthcdr 8 pins)) (nth i pins)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))
(local (defthmd ts-pw-state-shift
 (implies (and (natp i) (<= 8 i)) (equal (ts-mp-state-at (- i 8) (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)) (ts-mp-state-at i pins prior)))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (j (- i 8)) (k 8)))
 :in-theory (e/d (natp) (ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-mp-state-at nthcdr)) :do-not-induct t))))
(local (defthmd ts-pw-second-instruction
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
        (natp i) (<= 8 i) (< i 16))
   (and (ts-factor-clock-p 48 (- i 8) env) (ts-qa-clock-p env) (ts-qn-bits-p (nth i pins)))))
 :hints (("Goal" :use (ts-pw-lookup-entry ts-pw-pin-shift ts-pw-state-shift
    (:instance ts-pw-exponential-clock (age (- i 8)) (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)))
    (:instance ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry
       (n (- i 8)) (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 16)))
  :in-theory (union-theories '(ts-esub-entry ts-mp-env-at natp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-pw-count (n) (if (zp n) 0 (1+ (ts-pw-count (1- n))))))
(local (defthmd ts-pw-adjacent
 (implies (posp n) (equal (ts-mp-state-at n pins prior) (ts-row-state-after (ts-mp-state-at (1- n) pins prior) (nth (1- n) pins))))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory))))))
(local (defthmd ts-pw-before-edge
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
       (posp n) (<= n 15) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at n pins prior)) (ts-ard-word :prob probe (ts-mp-state-at (1- n) pins prior))))
 :hints (("Goal" :cases ((< (1- n) 8)) :use (ts-pw-adjacent
    (:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts (i (1- n)))
    (:instance ts-pw-second-instruction (i (1- n)))
    (:instance ts-pw-before-the-exponential-store-every-probability-row-retains-its-value
     (pc 47) (age (1- n)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))
    (:instance ts-pw-before-the-exponential-store-every-probability-row-retains-its-value
     (pc 48) (age (- (1- n) 8)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
 :in-theory (union-theories '(ts-mp-env-at natp posp (:e member-equal) (:e equal) (:e binary-+)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pw-before-store
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
       (natp n) (<= n 15) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at n pins prior)) (ts-ard-word :prob probe prior)))
 :hints (("Goal" :induct (ts-pw-count n) :in-theory (union-theories '((:induction ts-pw-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ts-pw-before-edge :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-pw-sixteen-clocks-write-the-trained-exponential-of-the-original-score-difference-and-preserve-the-other-rows
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
             (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at 16 pins prior))
      (if (equal probe (logapp 7 col head)) (ts-elu-ref (ts-esub-original head col prior)) (ts-ard-word :prob probe prior))))
 :hints (("Goal" :use (ts-elu-at-sixteen-clocks-the-original-score-difference-has-reached-the-trained-lookup-result
    (:instance ts-pw-adjacent (n 16)) (:instance ts-pw-before-store (n 15))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 16) (i 15))
    (:instance ts-pw-the-exponential-store-writes-exactly-one-32-bit-probability-row
       (pin (nth 15 pins)) (prior (ts-mp-state-at 15 pins prior))))
   :in-theory (union-theories '(ts-mp-env-at (:e natp) (:e posp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
