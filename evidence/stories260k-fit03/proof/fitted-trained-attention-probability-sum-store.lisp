; Bind the 24-clock attention probability loop to the fitted score and head memories.
(in-package "SV")
(include-book "fitted-trained-attention-probability-word-write" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(defun ts-padd-expr ()
 (s14-public-limit-term 40 (svex-call '+ (list (ts-hraw-q :sum nil) (ts-ard-bus :prob)))))
(defun ts-padd-simple (next) (ts-ahinit-simple :sum next))
(defun ts-padd-port (age actual)
 (let ((guard (m5d-vg-all (list (ts-factor-cursor 49 age)
      (if (equal age 2) (ts-product-clock-guard-defined '(40 31 48) (list (ts-hraw-q :sum nil) (ts-ard-bus :prob) (ts-exp-ss-source)))
       (ts-head-clock-sized 40 (ts-padd-simple nil)))))))
 (ts-qd-selected guard (if actual (if (equal age 7) (ts-ahinit-bus :sum 40) (ts-padd-simple t))
    (if (equal age 2) (ts-padd-expr) (ts-padd-simple nil))))))
(ts-factor-compare (ts-padd-port 2 t) (ts-padd-port 2 nil) ts-padd-stage-2)
(ts-factor-compare (ts-padd-port 3 t) (ts-padd-port 3 nil) ts-padd-stage-3)
(ts-factor-compare (ts-padd-port 4 t) (ts-padd-port 4 nil) ts-padd-stage-4)
(ts-factor-compare (ts-padd-port 5 t) (ts-padd-port 5 nil) ts-padd-stage-5)
(ts-factor-compare (ts-padd-port 6 t) (ts-padd-port 6 nil) ts-padd-stage-6)
(ts-factor-compare (ts-padd-port 7 t) (ts-padd-port 7 nil) ts-padd-stage-7)

(local (defthmd ts-padd-add
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
  (equal (svex-eval (svex-call '+ (list a b)) env) (+ (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(defun ts-padd-word (sum prob) (loghead 40 (+ sum prob)))
(defun ts-padd-ready (age env)
 (if (equal age 2) (and (unsigned-byte-p 40 (svex-eval (ts-hraw-q :sum nil) env)) (unsigned-byte-p 31 (svex-eval (ts-ard-bus :prob) env))
      (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) env))) (unsigned-byte-p 40 (svex-eval (ts-padd-simple nil) env))))
(local (defthmd ts-padd-value
 (implies (ts-padd-ready 2 env)
  (equal (svex-eval (ts-padd-expr) env) (ts-padd-word (svex-eval (ts-hraw-q :sum nil) env) (svex-eval (ts-ard-bus :prob) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-padd-expr ts-padd-ready ts-padd-word ts-padd-add ts-rng-width-on-an-integer
  acl2::unsigned-byte-p-forward (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-padd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-padd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-padd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-padd-known-equality m5d-vg-all ts-padd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-padd-guard (age)
 (m5d-vg-all (list (ts-factor-cursor 49 age)
      (if (equal age 2) (ts-product-clock-guard-defined '(40 31 48) (list (ts-hraw-q :sum nil) (ts-ard-bus :prob) (ts-exp-ss-source)))
       (ts-head-clock-sized 40 (ts-padd-simple nil))))))
(local (defthmd ts-padd-guard-on
 (implies (and (natp age) (ts-factor-clock-p 49 age env) (ts-padd-ready age env))
  (equal (svex-eval (ts-padd-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-padd-guard ts-padd-ready ts-padd-cursor-value ts-product-clock-defined-size-makes-the-test-true
    ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p ts-padd-eval-bitand ts-row-eval-of-integer m5d-vg-all
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-padd-all-ports
 (implies (member-equal age '(2 3 4 5 6 7)) (equal (svex-eval (ts-padd-port age t) env) (svex-eval (ts-padd-port age nil) env)))
 :hints (("Goal" :use (ts-padd-stage-2 ts-padd-stage-3 ts-padd-stage-4 ts-padd-stage-5 ts-padd-stage-6 ts-padd-stage-7)
    :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-padd-sum-bus
 (equal (svex-eval (ts-ahinit-bus bank n) env) (ts-ahead-data bank n env))
 :hints (("Goal" :induct (ts-ahinit-bus bank n) :in-theory (e/d (ts-ahinit-bus ts-ahead-data svex-eval svexlist-eval svex-apply)
  (ts-ahead-di 4vec-part-select 4vec-concat))))))
(local (defthmd ts-padd-pipeline
 (implies (and (member-equal age '(2 3 4 5 6 7)) (natp age) (ts-factor-clock-p 49 age env) (ts-padd-ready age env))
  (equal (if (equal age 7) (ts-ahead-data :sum 40 env) (svex-eval (ts-padd-simple t) env))
    (if (equal age 2) (ts-padd-word (svex-eval (ts-hraw-q :sum nil) env) (svex-eval (ts-ard-bus :prob) env))
        (svex-eval (ts-padd-simple nil) env))))
 :hints (("Goal" :use (ts-padd-guard-on ts-padd-all-ports ts-padd-value
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-padd-guard age)) (rhs (if (equal age 7) (ts-ahinit-bus :sum 40) (ts-padd-simple t))))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-padd-guard age)) (rhs (if (equal age 2) (ts-padd-expr) (ts-padd-simple nil)))))
  :in-theory (union-theories '(ts-padd-port ts-padd-guard ts-qd-selected ts-padd-sum-bus (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-padd-next-cell (head col ell pos limit)
 (cond ((< col pos) (ts-eprob-point 47 0 head (1+ col) ell pos limit))
       ((< head 7) (ts-eprob-point 47 0 (1+ head) 0 ell pos limit))
       (t (ts-eprob-point 50 0 0 0 ell pos limit))))
(defun ts-padd-slot (i head col ell pos limit)
 (if (< i 8) (ts-eprob-point 49 i head col ell pos limit) (ts-padd-next-cell head col ell pos limit)))
(defun ts-padd-entry (head col ell pos limit pins prior)
 (and (ts-cell-coordinates-p head col ell pos limit)
      (ts-resreg-state-p (ts-eprob-point 49 0 head col ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 8 pins prior)))
(defun ts-padd-step-p (i head col ell pos limit)
 (let ((s (ts-padd-slot i head col ell pos limit)))
 (and (equal (nth 2 s) 49) (equal (nth 3 s) i) (ts-kwalk-clock-p s)
      (equal (ts-body-next-coordinate s) (ts-padd-slot (1+ i) head col ell pos limit)))))
(local (fgl::def-fgl-thm ts-padd-step-bits
 (let ((i (loghead 3 a)) (head (loghead 3 h)) (col (loghead 7 j))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e)))
   (implies (ts-cell-coordinates-p head col ell pos limit) (ts-padd-step-p i head col ell pos limit))) :rule-classes nil))
(local (defthmd ts-padd-step
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 i))
   (ts-padd-step-p i head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-padd-step-bits (a i) (h head) (j col) (l ell) (p pos) (e limit)))
  :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-padd-count (n) (if (zp n) 0 (1+ (ts-padd-count (1- n))))))
(local (defthmd ts-padd-index
 (implies (and (posp n) (<= n 8)) (and (unsigned-byte-p 3 (1- n)) (natp (1- n)) (equal (1+ (1- n)) n) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-padd-advance
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp n) (<= n 8)
      (ts-resreg-state-p (ts-eprob-point 49 0 head col ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
  (ts-resreg-state-p (ts-padd-slot n head col ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-padd-count n) :in-theory (union-theories '((:induction ts-padd-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-padd-index (:instance ts-padd-step (i (1- n)))
  (:instance ts-kwalk-each-ordinary-cache-or-attention-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
    (s (ts-padd-slot (1- n) head col ell pos limit)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
  :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
  :in-theory (union-theories '(ts-padd-step-p ts-mp-env-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(natp zp ts-padd-slot (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-padd-the-eight-live-sum-clocks-reach-the-next-score-or-the-value-sweep
 (implies (ts-padd-entry head col ell pos limit pins prior)
  (ts-resreg-state-p (ts-padd-next-cell head col ell pos limit) (nth 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use ((:instance ts-padd-advance (n 8))) :in-theory (union-theories '(ts-padd-entry ts-padd-slot (:e natp) (:e <)) (theory 'minimal-theory)))))
(local (defthmd ts-padd-at
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (and (ts-resreg-state-p (ts-eprob-point 49 i head col ell pos limit) (nth i pins) (ts-mp-state-at i pins prior))
       (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :use ((:instance ts-padd-advance (n i)) (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8)))
  :in-theory (union-theories '(ts-padd-entry ts-padd-slot (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-padd-fields-sized
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp i) (< i 8))
   (and (unsigned-byte-p 7 i) (unsigned-byte-p 10 head)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-padd-decode
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-resreg-state-p (ts-eprob-point 49 i head col ell pos limit) pin prior)
       (ts-cell-coordinates-p head col ell pos limit) (natp i) (< i 8) (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 49 i env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
       (implies (bitp i) (ts-ard-clock-p :probability 49 i head col 0 env)))))
 :hints (("Goal" :use ts-padd-fields-sized :in-theory (union-theories '(ts-cell-coordinates-p ts-resreg-state-p ts-eprob-point ts-awalk-point ts-body-state ts-factor-clock-p ts-qa-clock-p
        ts-gain-row ts-ard-clock-p ts-ard-coordinates-p acl2::cons-equal car-cons cdr-cons
        member-equal (:e unsigned-byte-p) (:e ts-ard-pcs) (:e ts-ard-grid-p) (:e ts-ard-component-p)
        (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p 49 i env) (ts-qa-clock-p env)
       (equal (svex-eval (ts-gain-row) env) head) (implies (bitp i) (ts-ard-clock-p :probability 49 i head col 0 env)))))
 :hints (("Goal" :use (ts-padd-at (:instance ts-padd-decode (pin (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-padd-entry ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-elu-source-form
 (and (equal (ts-exp-ss-source) (ts-rms-ss t nil)) (equal (ts-fe-operand) (ts-div-source :a)))
 :hints (("Goal" :in-theory (enable ts-exp-ss-source ts-rms-ss ts-fe-operand ts-norm-a ts-div-source)))))


(local (defthmd ts-padd-next-arithmetic
 (implies (natp i) (and (posp (+ 1 i)) (integerp (+ 1 i)) (equal (+ -1 (+ 1 i)) i)))))
(local (defthmd ts-padd-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior)
   (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
  :in-theory (union-theories '(zp natp ts-padd-next-arithmetic) (theory 'minimal-theory))))))
(local (defthmd ts-padd-simple-follows
 (implies (and (member-equal bank '(:max :sum)) (natp i) (ts-qn-bits-p (nth i pins)))
   (equal (svex-eval (ts-ahinit-simple bank nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-ahinit-simple bank t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width (ts-ahead-width bank)) (path '("core" . "simple_value"))
   (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-padd-next-state ts-ahinit-simple ts-mp-env-at ts-factor-rising-env member-equal (:e ts-ahead-width) (:e car) (:e cdr) (:e consp)
     (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-padd-base
 (and (equal (ts-mp-state-at 0 pins prior) prior) (equal (ts-mp-state-at 1 pins prior) (ts-row-state-after prior (nth 0 pins))))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior))
   :in-theory (union-theories '((:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-padd-entry-sized
 (implies (ts-padd-entry head col ell pos limit pins prior) (unsigned-byte-p 3 head))
 :hints (("Goal" :in-theory (union-theories '(ts-padd-entry ts-cell-coordinates-p) (theory 'minimal-theory))))))
(local (defthmd ts-padd-sum-source
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-padd-at (:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
  :in-theory (union-theories '(ts-elu-source-form ts-ff-frame-the-sum-operand-reads-only-the-starting-register
    ts-resreg-state-p ts-ff-frame-aux-p ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-padd-read-windows
 (implies (ts-padd-entry head col ell pos limit pins prior)
      (and (ts-hraw-read-p 49 head (nth 0 pins) (nth 1 pins) prior) (ts-ard-read-p :probability 49 head col 0 (nth 0 pins) (nth 1 pins) prior)))
 :hints (("Goal" :use ((:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts (i 0))
   (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts (i 1)) ts-padd-entry-sized)
   :in-theory (union-theories '(ts-hraw-read-p ts-hraw-clock-p ts-ard-read-p ts-mp-env-at ts-factor-rising-env ts-padd-base
         (:e member-equal) (:e bitp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-padd-inputs (head col prior)
 (and (unsigned-byte-p 40 (ts-ahead-word :sum 40 head prior)) (unsigned-byte-p 31 (ts-ard-word :prob (logapp 7 col head) prior))))
(defun ts-padd-original (head col prior) (ts-padd-word (ts-ahead-word :sum 40 head prior) (ts-ard-word :prob (logapp 7 col head) prior)))
(local (defthmd ts-padd-at-issue
 (let ((env (ts-mp-env-at 2 pins prior)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (ts-padd-inputs head col prior))
   (and (ts-padd-ready 2 env) (equal (ts-padd-word (svex-eval (ts-hraw-q :sum nil) env) (svex-eval (ts-ard-bus :prob) env))
         (ts-padd-original head col prior)))))
 :hints (("Goal" :use (ts-padd-read-windows (:instance ts-padd-sum-source (i 2))
    (:instance ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head (pc 49) (row head)
       (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)))
    (:instance ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word (pc 49) (site :probability) (inner 0)
       (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins))))
   :expand ((ts-mp-state-at 2 pins prior))
   :in-theory (union-theories '(ts-padd-ready ts-padd-simple ts-padd-original ts-padd-inputs ts-hraw-index ts-ard-index ts-factor-rising-env ts-mp-env-at ts-padd-base
     (:e natp) (:e <) (:e ts-hraw-bank) (:e ts-ard-grid-p) (:e ts-ard-bank) (:e ts-ahead-width) (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-padd-width (unsigned-byte-p 40 (ts-padd-original head col prior))
 :hints (("Goal" :in-theory (enable ts-padd-original ts-padd-word bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-padd-through
 (let ((v (ts-padd-original head col prior)) (env (ts-mp-env-at i pins prior)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (ts-padd-inputs head col prior) (member-equal i '(2 3 4 5 6))
       (or (equal i 2) (equal (svex-eval (ts-ahinit-simple :sum nil) env) v)))
  (equal (svex-eval (ts-ahinit-simple :sum nil) (ts-mp-env-at (1+ i) pins prior)) v)))
 :hints (("Goal" :use (ts-padd-at-issue ts-padd-width (:instance ts-padd-pipeline (age i) (env (ts-mp-env-at i pins prior)))
   ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
   (:instance ts-padd-simple-follows (bank :sum)))
   :in-theory (union-theories '(ts-padd-ready ts-padd-simple member-equal  (:e member-equal) (:e car) (:e cdr) (:e consp) (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-padd-the-original-sum-and-probability-words-determine-the-retired-addition
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (ts-padd-inputs head col prior))
   (equal (ts-ahead-data :sum 40 (ts-mp-env-at 7 pins prior)) (ts-padd-original head col prior)))
 :hints (("Goal" :use (ts-padd-width (:instance ts-padd-through (i 2)) (:instance ts-padd-through (i 3)) (:instance ts-padd-through (i 4)) (:instance ts-padd-through (i 5)) (:instance ts-padd-through (i 6))
   (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts (i 7))
   (:instance ts-padd-pipeline (age 7) (env (ts-mp-env-at 7 pins prior))))
   :in-theory (union-theories '(ts-padd-ready ts-padd-simple  (:e binary-+) (:e natp) (:e <) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-padd-head-strobe
 (implies (and (member-equal bank '(:max :sum)) (ts-factor-clock-p 49 i env))
   (iff (ts-ahead-write-p bank env) (and (equal i 7) (eq bank :sum))))
 :hints (("Goal" :in-theory (union-theories '(ts-ahead-write-p ts-ahead-writers ts-factor-clock-p member-equal
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-padd-head-edge
 (let* ((env (ts-mp-env-at i pins prior)) (width (ts-ahead-width bank)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (member-equal bank '(:max :sum))
      (natp i) (< i 8) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at (1+ i) pins prior))
    (if (and (equal i 7) (eq bank :sum) (equal probe head)) (ts-ahead-data bank width env)
         (ts-ahead-word bank width probe (ts-mp-state-at i pins prior))))))
 :hints (("Goal" :use (ts-padd-entry-sized ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts
    (:instance ts-padd-head-strobe (env (ts-mp-env-at i pins prior)))
    (:instance ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
       (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)) (n (ts-ahead-width bank))))
   :in-theory (union-theories '(ts-padd-next-state ts-mp-env-at ts-ahead-width (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-padd-head-hold
 (let ((width (ts-ahead-width bank)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (member-equal bank '(:max :sum))
       (natp n) (<= n 7) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at n pins prior)) (ts-ahead-word bank width probe prior))))
 :hints (("Goal" :induct (ts-padd-count n) :in-theory (union-theories '((:induction ts-padd-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-padd-index (:instance ts-padd-head-edge (i (1- n)))) :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use ts-padd-base :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-padd-the-eight-addition-clocks-update-the-selected-head-sum-and-preserve-all-other-head-words
 (let ((width (ts-ahead-width bank)))
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (ts-padd-inputs head col prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at 8 pins prior))
      (if (and (eq bank :sum) (equal probe head)) (ts-padd-original head col prior) (ts-ahead-word bank width probe prior)))))
 :hints (("Goal" :use ((:instance ts-padd-head-edge (i 7)) (:instance ts-padd-head-hold (n 7))
   ts-padd-the-original-sum-and-probability-words-determine-the-retired-addition)
   :in-theory (union-theories '(ts-ahead-width (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-padd-loghead-identity
 (implies (and (unsigned-byte-p 40 sum) (unsigned-byte-p 31 probability)
             (<= (+ sum probability) 137438953472))
   (equal (ts-padd-word sum probability) (+ sum probability)))
 :hints (("Goal" :use ((:instance acl2::loghead-identity (acl2::size 40) (acl2::i (+ sum probability))))
  :in-theory (e/d (ts-padd-word unsigned-byte-p integer-range-p) (loghead)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-padd-the-exponential-sum-is-exact-on-the-full-causal-range
 (implies (and (natp terms) (< terms 128) (natp sum) (<= sum (* terms 1073741824))
      (posp probability) (<= probability 1073741824))
   (and (equal (ts-padd-word sum probability) (+ sum probability))
        (posp (ts-padd-word sum probability))
        (<= (ts-padd-word sum probability) (* (1+ terms) 1073741824))
        (signed-byte-p 40 (ts-padd-word sum probability))))
 :hints (("Goal" :use ts-padd-loghead-identity
   :in-theory (e/d (natp posp signed-byte-p unsigned-byte-p integer-range-p) (ts-padd-word)) :do-not '(preprocess) :do-not-induct t)))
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

(defun ts-pres-head (bank n probe pins prior)
 (equal (ts-ahead-word bank (ts-ahead-width bank) probe (ts-mp-state-at n pins prior))
        (ts-ahead-word bank (ts-ahead-width bank) probe prior)))
(local (defthmd ts-pres-head-quiet
 (implies (and (member-equal pc '(47 48)) (member-equal bank '(:max :sum)) (ts-factor-clock-p pc age env))
   (not (ts-ahead-write-p bank env)))
 :hints (("Goal" :in-theory (union-theories '(ts-ahead-write-p ts-ahead-writers ts-factor-clock-p member-equal
   (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pres-head-edge
 (let* ((i (1- n)) (env (ts-mp-env-at i pins prior)) (width (ts-ahead-width bank)))
 (implies (and (member-equal pc '(47 48)) (member-equal bank '(:max :sum)) (posp n)
               (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at n pins prior))
     (ts-ahead-word bank width probe (ts-mp-state-at i pins prior)))))
 :hints (("Goal" :use ((:instance ts-pres-head-quiet (env (ts-mp-env-at (1- n) pins prior)))
    (:instance ts-pw-adjacent)
    (:instance ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
        (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)) (n (ts-ahead-width bank))))
  :in-theory (union-theories '(ts-mp-env-at ts-ahead-width (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pres-the-first-two-instructions-preserve-the-head-words
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
               (member-equal bank '(:max :sum)) (natp n) (<= n 16) (unsigned-byte-p 4 probe))
   (ts-pres-head bank n probe pins prior))
 :hints (("Goal" :induct (ts-pw-count n) :in-theory (union-theories '((:induction ts-pw-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((< (1- n) 8))
   :use ((:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts (i (1- n)))
         (:instance ts-pw-second-instruction (i (1- n)))
         (:instance ts-pres-head-edge (pc 47) (age (1- n))) (:instance ts-pres-head-edge (pc 48) (age (- (1- n) 8))))
   :in-theory (union-theories '(ts-pres-head natp posp zp (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-pres-head natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))

(defun ts-prob-cell-entry (head col ell pos limit pins prior)
 (and (ts-esub-entry head col ell pos limit pins prior) (ts-nc-live-window-p 24 pins prior)))
(local (defthmd ts-pcell-shift16
 (and (equal (nth 0 (nthcdr 16 pins)) (nth 16 pins))
      (equal (ts-mp-state-at 8 (nthcdr 16 pins) (ts-mp-state-at 16 pins prior)) (ts-mp-state-at 24 pins prior)))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
   (:e natp) (:e binary-+) (:e nfix) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pcell-sum-entry
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
  (ts-padd-entry head col ell pos limit (nthcdr 16 pins) (ts-mp-state-at 16 pins prior)))
 :hints (("Goal" :use (ts-pcell-shift16 ts-elu-at-sixteen-clocks-the-original-score-difference-has-reached-the-trained-lookup-result
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 16) (n 8)))
 :in-theory (union-theories '(ts-padd-entry ts-prob-cell-entry ts-esub-entry (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-pcell-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c))) (and (unsigned-byte-p 4 head) (unsigned-byte-p 10 (logapp 7 col head))))
 :rule-classes nil))
(local (defthmd ts-pcell-bounds
 (implies (ts-esub-entry head col ell pos limit pins prior)
   (and (unsigned-byte-p 4 head) (unsigned-byte-p 10 (logapp 7 col head))))
 :hints (("Goal" :use ((:instance ts-pcell-bounds-bits (h head) (c col)))
   :in-theory (union-theories '(ts-esub-entry ts-cell-coordinates-p acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-pcell-original-lookup-width
 (and (unsigned-byte-p 31 (ts-elu-ref (ts-esub-original head col prior)))
      (posp (ts-elu-ref (ts-esub-original head col prior)))
      (<= (ts-elu-ref (ts-esub-original head col prior)) 1073741824))
 :hints (("Goal" :use ((:instance s14-exp-index-bounds (a (ts-esub-original head col prior)))
  (:instance s14-exp-legal-model-word (i (s14-exp-index-of (ts-esub-original head col prior)))))
 :in-theory (union-theories '(ts-elu-ref ts-esub-original ts-gap-word bitops::unsigned-byte-p-of-loghead (:e nfix) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pcell-the-24-live-clocks-update-only-the-selected-head-sum-by-adding-the-trained-exponential
 (let ((width (ts-ahead-width bank)) (value (ts-elu-ref (ts-esub-original head col prior))))
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior)
   (unsigned-byte-p 40 (ts-ahead-word :sum 40 head prior)) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
 (equal (ts-ahead-word bank width probe (ts-mp-state-at 24 pins prior))
  (if (and (eq bank :sum) (equal probe head))
      (ts-padd-word (ts-ahead-word :sum 40 head prior) value)
      (ts-ahead-word bank width probe prior)))))
 :hints (("Goal" :use (ts-pcell-shift16 ts-pcell-sum-entry ts-pcell-bounds ts-pcell-original-lookup-width
    (:instance ts-pres-the-first-two-instructions-preserve-the-head-words (n 16))
    (:instance ts-pres-the-first-two-instructions-preserve-the-head-words (n 16) (bank :sum) (probe head))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
    (:instance ts-pw-sixteen-clocks-write-the-trained-exponential-of-the-original-score-difference-and-preserve-the-other-rows (probe (logapp 7 col head)))
    (:instance ts-padd-the-eight-addition-clocks-update-the-selected-head-sum-and-preserve-all-other-head-words
       (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior))))
   :in-theory (union-theories '(ts-prob-cell-entry ts-padd-inputs ts-padd-original ts-pres-head (:e ts-ahead-width)
     (:e member-equal) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-pcell-16-shift-pin (equal (nth 8 (nthcdr 16 pins)) (nth 24 pins))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr (:e natp) (:e binary-+) (:e nfix) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-pcell-a-single-24-clock-entry-advances-to-the-next-causal-score-or-the-value-sweep
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
 (ts-resreg-state-p (ts-padd-next-cell head col ell pos limit) (nth 24 pins) (ts-mp-state-at 24 pins prior)))
 :hints (("Goal" :use (ts-pcell-sum-entry ts-pcell-shift16 ts-pcell-16-shift-pin
  (:instance ts-padd-the-eight-live-sum-clocks-reach-the-next-score-or-the-value-sweep (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior))))
 :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-pcell-sum-probability-hold
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (natp n) (<= n 8) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at n pins prior)) (ts-ard-word :prob probe prior)))
 :hints (("Goal" :induct (ts-padd-count n) :in-theory (union-theories '((:induction ts-padd-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-padd-index ts-pw-adjacent
    (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts (i (1- n)))
    (:instance ts-pw-before-the-exponential-store-every-probability-row-retains-its-value
       (pc 49) (age (1- n)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :in-theory (union-theories '(ts-mp-env-at posp natp zp (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-pcell-the-24-clock-body-updates-only-the-selected-probability-from-the-original-score-difference
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :prob probe (ts-mp-state-at 24 pins prior))
      (if (equal probe (logapp 7 col head)) (ts-elu-ref (ts-esub-original head col prior)) (ts-ard-word :prob probe prior))))
 :hints (("Goal" :use (ts-pcell-shift16 ts-pcell-sum-entry
    (:instance ts-pcell-sum-probability-hold (n 8) (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
    ts-pw-sixteen-clocks-write-the-trained-exponential-of-the-original-score-difference-and-preserve-the-other-rows)
  :in-theory (union-theories '(ts-prob-cell-entry (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-pcell-score-enable
 (implies (and (member-equal pc '(47 48 49)) (member-equal plane '(0 1 2)) (ts-qa-clock-p env) (ts-factor-clock-p pc age env))
  (equal (svex-eval (ts-aw-enable :score plane) env) 0))
 :hints (("Goal" :use ((:instance ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks (bank :score)))
   :in-theory (union-theories '(ts-factor-clock-p ts-aw-write-p member-equal (:e ts-ard-planes) (:e ts-aw-fast) (:e ts-aw-slow)
     (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-pcell-pack-score
 (equal (ts-ard-pack :score (4vec-concat 16 a 0) (4vec-concat 16 b 0) (4vec-concat 16 c 0)) (ts-ard-pack :score a b c))))
(local (defthmd ts-pcell-score-packed
 (equal (ts-ard-word :score probe st)
  (ts-ard-pack :score (ts-awr-word :score 0 probe st) (ts-awr-word :score 1 probe st) (ts-awr-word :score 2 probe st)))
 :hints (("Goal" :in-theory (union-theories '(ts-ard-word ts-awr-word ts-pcell-pack-score (:e ts-ard-width) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pcell-score-quiet
 (let ((env (ts-qn-env pin prior)))
 (implies (and (member-equal pc '(47 48 49)) (ts-qn-bits-p pin) (ts-factor-clock-p pc age env) (ts-qa-clock-p env)
   (unsigned-byte-p 10 probe))
  (equal (ts-ard-word :score probe (ts-row-state-after prior pin)) (ts-ard-word :score probe prior))))
 :hints (("Goal" :use ((:instance ts-pcell-score-enable (plane 0) (env (ts-qn-env pin prior)))
    (:instance ts-pcell-score-enable (plane 1) (env (ts-qn-env pin prior)))
    (:instance ts-pcell-score-enable (plane 2) (env (ts-qn-env pin prior)))
    (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (bank :score) (plane 0))
    (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (bank :score) (plane 1))
    (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (bank :score) (plane 2)))
  :in-theory (union-theories '(ts-pcell-score-packed ts-awr-row-p (:e member-equal) (:e ts-ard-planes) (:e ts-ard-wide) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-pcell-first-sixteen-preserve-the-score-rows
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior)
               (natp n) (<= n 16) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at n pins prior)) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-pw-count n) :in-theory (union-theories '((:induction ts-pw-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((< (1- n) 8))
   :use ((:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts (i (1- n)))
         (:instance ts-pw-second-instruction (i (1- n)))
         ts-pw-adjacent
         (:instance ts-pcell-score-quiet (pc 47) (age (1- n)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))
         (:instance ts-pcell-score-quiet (pc 48) (age (- (1- n) 8)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :in-theory (union-theories '(ts-mp-env-at natp posp zp (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pcell-sum-score-hold
 (implies (and (ts-padd-entry head col ell pos limit pins prior) (natp n) (<= n 8) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at n pins prior)) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-padd-count n) :in-theory (union-theories '((:induction ts-padd-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-padd-index ts-pw-adjacent
    (:instance ts-padd-the-single-live-sum-entry-determines-the-clocks-and-original-memory-contacts (i (1- n)))
    (:instance ts-pcell-score-quiet
       (pc 49) (age (1- n)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :in-theory (union-theories '(ts-mp-env-at posp natp zp (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-pcell-all-24-clocks-preserve-every-scaled-score-row
 (implies (and (ts-prob-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 24 pins prior)) (ts-ard-word :score probe prior)))
 :hints (("Goal" :use (ts-pcell-shift16 ts-pcell-sum-entry
    (:instance ts-pcell-sum-score-hold (n 8) (pins (nthcdr 16 pins)) (prior (ts-mp-state-at 16 pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 24) (i 16))
    (:instance ts-pcell-first-sixteen-preserve-the-score-rows (n 16)))
  :in-theory (union-theories '(ts-prob-cell-entry (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
