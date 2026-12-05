; Derive all four head memory reads and the signed maximum write from the original selected head and score rows.
(in-package "SV")
(include-book "fitted-trained-attention-score-scaling-instruction-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-hraw-bank (pc) (if (member-equal pc '(46 47)) :max :sum))
(defun ts-hraw-row (pc) (if (equal pc 52) (s14-public-limit-term 3 (svex-call 'rsh (list 3 (ts-gain-row)))) (s14-public-limit-term 3 (ts-gain-row))))
(defun ts-hraw-q (bank next) (ts-launch-word (ts-ahead-width bank) (if (eq bank :max) '("core" . "max_q") '("core" . "sum_q")) next))
(defun ts-hraw-bus (bank n address)
 (if (zp n) 0 (svex-call 'concat (list (1- n) (ts-hraw-bus bank (1- n) address)
   (svex-call 'partsel (list address 1 (s14-public-limit-term 16 (ts-ahead-ram bank (1- n) nil))))))))
(defun ts-hraw-source (pc age)
 (let ((bank (ts-hraw-bank pc))) (if (equal age 0) (ts-hraw-bus bank (ts-ahead-width bank) (ts-hraw-row pc)) (ts-hraw-q bank nil))))
(defun ts-hraw-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized (if (equal pc 52) 6 3) (ts-gain-row))
     (ts-head-clock-sized (ts-ahead-width (ts-hraw-bank pc)) (ts-hraw-source pc age)))))
(defun ts-hraw-port (pc age actual)
 (ts-qd-selected (ts-hraw-guard pc age) (if actual (ts-hraw-q (ts-hraw-bank pc) t) (ts-hraw-source pc age))))
(ts-factor-compare (ts-hraw-port 46 0 t) (ts-hraw-port 46 0 nil) ts-hraw-46-0)
(ts-factor-compare (ts-hraw-port 46 1 t) (ts-hraw-port 46 1 nil) ts-hraw-46-1)
(ts-factor-compare (ts-hraw-port 47 0 t) (ts-hraw-port 47 0 nil) ts-hraw-47-0)
(ts-factor-compare (ts-hraw-port 47 1 t) (ts-hraw-port 47 1 nil) ts-hraw-47-1)
(ts-factor-compare (ts-hraw-port 49 0 t) (ts-hraw-port 49 0 nil) ts-hraw-49-0)
(ts-factor-compare (ts-hraw-port 49 1 t) (ts-hraw-port 49 1 nil) ts-hraw-49-1)
(ts-factor-compare (ts-hraw-port 52 0 t) (ts-hraw-port 52 0 nil) ts-hraw-52-0)
(ts-factor-compare (ts-hraw-port 52 1 t) (ts-hraw-port 52 1 nil) ts-hraw-52-1)

(local (defthmd ts-hraw-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-hraw-names-p (bank n)
 (if (zp n) t (and (ts-head-weight-path-compatible-p (ts-ahead-path bank (1- n))) (ts-hraw-names-p bank (1- n))))))
(local (defthmd ts-hraw-name-at
 (implies (and (ts-hraw-names-p bank n) (natp n) (natp bit) (< bit n)) (ts-head-weight-path-compatible-p (ts-ahead-path bank bit)))
 :hints (("Goal" :induct (ts-hraw-names-p bank n) :in-theory (e/d (ts-hraw-names-p) (ts-ahead-path ts-head-weight-path-compatible-p))))))
(local (defthmd ts-hraw-path-ok
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank))) (ts-head-weight-path-compatible-p (ts-ahead-path bank bit)))
 :hints (("Goal" :use ((:instance ts-hraw-name-at (n (ts-ahead-width bank))))
   :in-theory (union-theories '(member-equal (:e ts-ahead-width) (:e ts-hraw-names-p) (:e natp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-hraw-before
 (implies (and (member-equal bank '(:max :sum)) (natp bit) (< bit (ts-ahead-width bank)))
 (equal (svex-eval (ts-ahead-ram bank bit nil) (ts-qn-env pin prior)) (ts-ahead-storage bank bit prior)))
 :hints (("Goal" :use (ts-hraw-path-ok (:instance ts-hraw-old-register-lookup (p pin) (path (ts-ahead-path bank bit))))
      :in-theory (union-theories '(ts-ahead-ram ts-ahead-storage) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-hraw-eval-rhs
 (equal (svex-eval (svex-call 'partsel (list address 1 (s14-public-limit-term 16 source))) env)
    (4vec-part-select (svex-eval address env) 1 (4vec-concat 16 (svex-eval source env) 0)))
 :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply) (4vec-part-select 4vec-concat))))))
(local (defthmd ts-hraw-framed
  (implies (unsigned-byte-p 4 row)
   (equal (4vec-part-select row 1 (4vec-concat 16 word 0)) (4vec-part-select row 1 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))

(local (defun ts-hraw-count (n) (if (zp n) 0 (1+ (ts-hraw-count (1- n))))))
(local (defthmd ts-hraw-accumulate
 (implies (and (member-equal bank '(:max :sum)) (natp n) (<= n (ts-ahead-width bank))
    (unsigned-byte-p 4 (svex-eval address (ts-qn-env pin prior))))
  (equal (svex-eval (ts-hraw-bus bank n address) (ts-qn-env pin prior))
    (ts-ahead-word bank n (svex-eval address (ts-qn-env pin prior)) prior)))
 :hints (("Goal" :induct (ts-hraw-count n) :in-theory (union-theories '((:induction ts-hraw-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-hraw-before (bit (1- n))))
   :expand ((ts-hraw-bus bank n address) (:free (row) (ts-ahead-word bank n row prior)))
   :in-theory (union-theories '(ts-ahead-bit ts-hraw-eval-rhs ts-hraw-framed ts-row-eval-constant-width-concat natp posp zp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-hraw-bus bank 0 address) (:free (row) (ts-ahead-word bank 0 row prior)))
   :in-theory (union-theories '(ts-row-eval-of-integer natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defun ts-hraw-index (pc head) (if (equal pc 52) (logtail 3 head) head))
(local (defthmd ts-hraw-addr-size
 (implies (unsigned-byte-p (if (equal pc 52) 6 3) head)
  (and (unsigned-byte-p 4 (ts-hraw-index pc head)) (equal (loghead 3 (ts-hraw-index pc head)) (ts-hraw-index pc head))))
 :hints (("Goal" :in-theory (enable ts-hraw-index bitops::unsigned-byte-p-of-logtail acl2::loghead-identity unsigned-byte-p integer-range-p)))))
(local (defthmd ts-hraw-rsh (implies (integerp (svex-eval x env)) (equal (svex-eval (svex-call 'rsh (list 3 x)) env) (logtail 3 (svex-eval x env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-rsh 4vec-shift-core logtail)))))
(local (defthmd ts-hraw-address-value
 (implies (and (unsigned-byte-p (if (equal pc 52) 6 3) head) (equal (svex-eval (ts-gain-row) env) head))
   (equal (svex-eval (ts-hraw-row pc) env) (ts-hraw-index pc head)))
 :hints (("Goal" :use (ts-hraw-addr-size) :cases ((equal pc 52))
    :in-theory (union-theories '(ts-hraw-index ts-hraw-row ts-rng-width-on-an-integer ts-row-eval-of-integer
       ts-hraw-rsh acl2::unsigned-byte-p-forward (:t logtail) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-hraw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-hraw-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-hraw-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-hraw-known-equality m5d-vg-all ts-hraw-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-hraw-clock-p (pc age row env)
 (and (member-equal pc '(46 47 49 52)) (bitp age) (ts-factor-clock-p pc age env)
      (unsigned-byte-p (if (equal pc 52) 6 3) row) (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-hraw-from-original-planes
 (let ((bk (ts-hraw-bank pc)) (env (ts-qn-env p prior)))
 (implies (ts-hraw-clock-p pc 0 row env)
   (equal (svex-eval (ts-hraw-source pc 0) env) (ts-ahead-word bk (ts-ahead-width bk) (ts-hraw-index pc row) prior))))
 :hints (("Goal" :use ((:instance ts-hraw-accumulate (bank (ts-hraw-bank pc)) (n (ts-ahead-width (ts-hraw-bank pc))) (address (ts-hraw-row pc)) (pin p))
       (:instance ts-hraw-address-value (head row) (env (ts-qn-env p prior))) (:instance ts-hraw-addr-size (head row)))
   :in-theory (union-theories '(ts-hraw-source ts-hraw-clock-p ts-hraw-bank ts-ahead-width (:e member-equal) (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hraw-guard-on
 (implies (and (ts-hraw-clock-p pc age row env) (unsigned-byte-p (ts-ahead-width (ts-hraw-bank pc)) (svex-eval (ts-hraw-source pc age) env)))
    (equal (svex-eval (ts-hraw-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-hraw-guard ts-hraw-clock-p ts-hraw-cursor-value ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-hraw-eval-bitand ts-row-eval-of-integer ts-ahead-width ts-hraw-bank member-equal bitp
    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e 4vec-bitand) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hraw-pairs
 (implies (and (member-equal pc '(46 47 49 52)) (bitp age))
  (equal (svex-eval (ts-hraw-port pc age t) env) (svex-eval (ts-hraw-port pc age nil) env)))
 :hints (("Goal" :use (ts-hraw-46-0 ts-hraw-46-1 ts-hraw-47-0 ts-hraw-47-1 ts-hraw-49-0 ts-hraw-49-1 ts-hraw-52-0 ts-hraw-52-1)
   :in-theory (union-theories '(member-equal bitp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hraw-contact
 (implies (and (ts-hraw-clock-p pc age row env) (unsigned-byte-p (ts-ahead-width (ts-hraw-bank pc)) (svex-eval (ts-hraw-source pc age) env)))
   (equal (svex-eval (ts-hraw-q (ts-hraw-bank pc) t) env) (svex-eval (ts-hraw-source pc age) env)))
 :hints (("Goal" :use (ts-hraw-pairs ts-hraw-guard-on
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-hraw-guard pc age)) (rhs (ts-hraw-q (ts-hraw-bank pc) t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-hraw-guard pc age)) (rhs (ts-hraw-source pc age))))
   :in-theory (union-theories '(ts-hraw-clock-p ts-hraw-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hraw-q-follow
 (implies (and (member-equal bank '(:max :sum)) (ts-qn-bits-p p))
   (equal (svex-eval (ts-hraw-q bank nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-hraw-q bank t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-hraw-q ts-ahead-width ts-rad-a-physical-state-word-follows-one-clock
      member-equal car-cons cdr-cons (:e ts-head-weight-path-compatible-p) (:e natp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-hraw-read-p (pc row r h prior)
 (and (ts-qn-bits-p r) (ts-qn-bits-p h) (ts-hraw-clock-p pc 0 row (ts-qn-env r prior))
      (ts-hraw-clock-p pc 1 row (ts-factor-rising-env r h prior))))
(local (defthmd ts-hraw-bank-ok (member-equal (ts-hraw-bank pc) '(:max :sum))
 :hints (("Goal" :in-theory (enable ts-hraw-bank)))))
(defthmd ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head
 (let* ((bk (ts-hraw-bank pc)) (word (ts-ahead-word bk (ts-ahead-width bk) (ts-hraw-index pc row) prior)))
  (implies (and (ts-hraw-read-p pc row r h prior) (unsigned-byte-p (ts-ahead-width bk) word))
   (equal (svex-eval (ts-hraw-q bk nil) (ts-factor-rising-env h issue (ts-row-state-after prior r))) word)))
 :hints (("Goal" :use (ts-hraw-bank-ok (:instance ts-hraw-from-original-planes (p r))
    (:instance ts-hraw-contact (age 0) (env (ts-qn-env r prior)))
    (:instance ts-hraw-contact (age 1) (env (ts-factor-rising-env r h prior)))
    (:instance ts-hraw-q-follow (bank (ts-hraw-bank pc)) (p r) (q h))
    (:instance ts-hraw-q-follow (bank (ts-hraw-bank pc)) (p h) (q issue) (prior (ts-row-state-after prior r))))
  :expand ((ts-hraw-source pc 1))
  :in-theory (union-theories '(ts-hraw-read-p ts-factor-rising-env (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-hmax-expected ()
 (let ((m (svex-call 'signx (list 48 (ts-hraw-q :max nil)))) (s (svex-call 'signx (list 40 (ts-ard-bus :score)))))
  (s14-public-limit-term 48 (ts-slow-select (m5d-vg-test '< s m) m s))))
(defun ts-hmax-guard (age)
 (m5d-vg-all (list (ts-factor-cursor 46 age)
   (if (equal age 2) (ts-product-clock-guard-defined '(48 40) (list (ts-hraw-q :max nil) (ts-ard-bus :score)))
       (ts-head-clock-sized 48 (ts-ahinit-simple :max nil))))))
(defun ts-hmax-port (age actual)
 (ts-qd-selected (ts-hmax-guard age)
    (if actual (if (equal age 7) (ts-ahinit-bus :max 48) (ts-ahinit-simple :max t))
       (if (equal age 2) (ts-hmax-expected) (ts-ahinit-simple :max nil)))))
(ts-factor-compare (ts-hmax-port 2 t) (ts-hmax-port 2 nil) ts-hmax-stage-2)
(ts-factor-compare (ts-hmax-port 3 t) (ts-hmax-port 3 nil) ts-hmax-stage-3)
(ts-factor-compare (ts-hmax-port 4 t) (ts-hmax-port 4 nil) ts-hmax-stage-4)
(ts-factor-compare (ts-hmax-port 5 t) (ts-hmax-port 5 nil) ts-hmax-stage-5)
(ts-factor-compare (ts-hmax-port 6 t) (ts-hmax-port 6 nil) ts-hmax-stage-6)
(ts-factor-compare (ts-hmax-port 7 t) (ts-hmax-port 7 nil) ts-hmax-stage-7)

(defun ts-hmax-word (old score) (loghead 48 (max (logext 48 old) (logext 40 score))))
(defun ts-hmax-ready (age env)
 (if (equal age 2) (and (unsigned-byte-p 48 (svex-eval (ts-hraw-q :max nil) env)) (unsigned-byte-p 40 (svex-eval (ts-ard-bus :score) env)))
   (unsigned-byte-p 48 (svex-eval (ts-ahinit-simple :max nil) env))))
(local (defthmd ts-hmax-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))

(local (defthmd ts-hmax-compare
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-< bool->vec 4vec-concat)))))
(local (defthmd ts-hmax-select
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))

(local (defthmd ts-hmax-value
 (let ((m (svex-eval (ts-hraw-q :max nil) env)) (s (svex-eval (ts-ard-bus :score) env)))
 (implies (ts-hmax-ready 2 env) (equal (svex-eval (ts-hmax-expected) env) (ts-hmax-word m s))))
 :hints (("Goal" :in-theory (union-theories '(ts-hmax-expected ts-hmax-ready ts-hmax-word max ts-hmax-select ts-hmax-numeric-sign ts-hmax-compare
    ts-rng-width-on-an-integer acl2::unsigned-byte-p-forward (:t logext) bitp (:e posp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hmax-guard-on
 (implies (and (natp age) (ts-factor-clock-p 46 age env) (ts-hmax-ready age env))
  (equal (svex-eval (ts-hmax-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-hmax-guard ts-hmax-ready ts-hraw-cursor-value ts-product-clock-defined-size-makes-the-test-true
    ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p ts-hraw-eval-bitand ts-row-eval-of-integer m5d-vg-all
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hmax-bus-eval
 (equal (svex-eval (ts-ahinit-bus bank n) env) (ts-ahead-data bank n env))
 :hints (("Goal" :induct (ts-ahinit-bus bank n) :in-theory (e/d (ts-ahinit-bus ts-ahead-data svex-eval svexlist-eval svex-apply)
        (ts-ahead-di 4vec-part-select 4vec-concat))))))

(local (defthmd ts-hmax-all-ports
 (implies (member-equal age '(2 3 4 5 6 7)) (equal (svex-eval (ts-hmax-port age t) env) (svex-eval (ts-hmax-port age nil) env)))
 :hints (("Goal" :use (ts-hmax-stage-2 ts-hmax-stage-3 ts-hmax-stage-4 ts-hmax-stage-5 ts-hmax-stage-6 ts-hmax-stage-7)
    :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-hmax-pipeline
 (implies (and (member-equal age '(2 3 4 5 6 7)) (natp age) (ts-factor-clock-p 46 age env) (ts-hmax-ready age env))
  (equal (if (equal age 7) (ts-ahead-data :max 48 env) (svex-eval (ts-ahinit-simple :max t) env))
    (if (equal age 2) (ts-hmax-word (svex-eval (ts-hraw-q :max nil) env) (svex-eval (ts-ard-bus :score) env))
        (svex-eval (ts-ahinit-simple :max nil) env))))
 :hints (("Goal" :use (ts-hmax-guard-on ts-hmax-all-ports ts-hmax-value
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-hmax-guard age)) (rhs (if (equal age 7) (ts-ahinit-bus :max 48) (ts-ahinit-simple :max t))))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-hmax-guard age)) (rhs (if (equal age 2) (ts-hmax-expected) (ts-ahinit-simple :max nil)))))
  :in-theory (union-theories '(ts-hmax-port ts-qd-selected ts-hmax-bus-eval (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-hmax-next-arithmetic
 (implies (natp i) (and (posp (+ 1 i)) (integerp (+ 1 i)) (equal (+ -1 (+ 1 i)) i)))))
(local (defthmd ts-hmax-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior)
   (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
  :in-theory (union-theories '(zp natp ts-hmax-next-arithmetic) (theory 'minimal-theory))))))
(local (defthmd ts-hmax-simple-follows
 (implies (and (member-equal bank '(:max :sum)) (natp i) (ts-qn-bits-p (nth i pins)))
   (equal (svex-eval (ts-ahinit-simple bank nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-ahinit-simple bank t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width (ts-ahead-width bank)) (path '("core" . "simple_value"))
   (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-hmax-next-state ts-ahinit-simple ts-mp-env-at ts-factor-rising-env member-equal (:e ts-ahead-width) (:e car) (:e cdr) (:e consp)
     (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-hmax-base
 (and (equal (ts-mp-state-at 0 pins prior) prior) (equal (ts-mp-state-at 1 pins prior) (ts-row-state-after prior (nth 0 pins))))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior))
   :in-theory (union-theories '((:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-hmax-entry-sized
 (implies (ts-scw-entry pc head col ell pos limit pins prior) (unsigned-byte-p 3 head))
 :hints (("Goal" :in-theory (union-theories '(ts-scw-entry ts-scale-p) (theory 'minimal-theory))))))
(local (defthmd ts-hmax-read-windows
 (implies (ts-scw-entry 46 head col ell pos limit pins prior)
      (and (ts-hraw-read-p 46 head (nth 0 pins) (nth 1 pins) prior) (ts-ard-read-p :score 46 head col 0 (nth 0 pins) (nth 1 pins) prior)))
 :hints (("Goal" :use ((:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 46) (i 0))
   (:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 46) (i 1)) (:instance ts-hmax-entry-sized (pc 46)))
   :in-theory (union-theories '(ts-hraw-read-p ts-hraw-clock-p ts-ard-read-p ts-mp-env-at ts-factor-rising-env ts-hmax-base
        (:e ts-scale-clocks) (:e member-equal) (:e bitp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-hmax-inputs (head col prior)
 (and (unsigned-byte-p 48 (ts-ahead-word :max 48 head prior)) (unsigned-byte-p 40 (ts-ard-word :score (logapp 7 col head) prior))))
(defun ts-hmax-original (head col prior) (ts-hmax-word (ts-ahead-word :max 48 head prior) (ts-ard-word :score (logapp 7 col head) prior)))
(local (defthmd ts-hmax-at-issue
 (let ((env (ts-mp-env-at 2 pins prior)))
 (implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (and (ts-hmax-ready 2 env) (equal (ts-hmax-word (svex-eval (ts-hraw-q :max nil) env) (svex-eval (ts-ard-bus :score) env))
         (ts-hmax-original head col prior)))))
 :hints (("Goal" :use (ts-hmax-read-windows
    (:instance ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head (pc 46) (row head)
       (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)))
    (:instance ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word (pc 46) (site :score) (inner 0)
       (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins))))
   :expand ((ts-mp-state-at 2 pins prior))
   :in-theory (union-theories '(ts-hmax-ready ts-hmax-original ts-hmax-inputs ts-hraw-index ts-ard-index ts-factor-rising-env ts-mp-env-at ts-hmax-base
     (:e ts-hraw-bank) (:e ts-ard-grid-p) (:e ts-ard-bank) (:e ts-ahead-width) (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hmax-width (unsigned-byte-p 48 (ts-hmax-original head col prior))
 :hints (("Goal" :in-theory (enable ts-hmax-original ts-hmax-word bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-hmax-through
 (let ((v (ts-hmax-original head col prior)) (env (ts-mp-env-at i pins prior)))
 (implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (member-equal i '(2 3 4 5 6))
       (or (equal i 2) (equal (svex-eval (ts-ahinit-simple :max nil) env) v)))
  (equal (svex-eval (ts-ahinit-simple :max nil) (ts-mp-env-at (1+ i) pins prior)) v)))
 :hints (("Goal" :use (ts-hmax-at-issue ts-hmax-width (:instance ts-hmax-pipeline (age i) (env (ts-mp-env-at i pins prior)))
   (:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 46))
   (:instance ts-hmax-simple-follows (bank :max)))
   :in-theory (union-theories '(ts-hmax-ready member-equal (:e ts-scale-clocks) (:e member-equal) (:e car) (:e cdr) (:e consp) (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-hmax-the-signed-maximum-of-the-two-original-memory-words-reaches-the-store
 (implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (equal (ts-ahead-data :max 48 (ts-mp-env-at 7 pins prior)) (ts-hmax-original head col prior)))
 :hints (("Goal" :use (ts-hmax-width (:instance ts-hmax-through (i 2)) (:instance ts-hmax-through (i 3)) (:instance ts-hmax-through (i 4)) (:instance ts-hmax-through (i 5)) (:instance ts-hmax-through (i 6))
   (:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 46) (i 7))
   (:instance ts-hmax-pipeline (age 7) (env (ts-mp-env-at 7 pins prior))))
   :in-theory (union-theories '(ts-hmax-ready (:e ts-scale-clocks) (:e binary-+) (:e natp) (:e <) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-hmax-strobe
 (implies (and (member-equal pc '(44 45 46)) (member-equal bank '(:max :sum)) (ts-factor-clock-p pc i env))
   (iff (ts-ahead-write-p bank env) (and (equal pc 46) (equal i 7) (equal bank :max))))
 :hints (("Goal" :in-theory (union-theories '(ts-ahead-write-p ts-ahead-writers ts-factor-clock-p member-equal
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-hmax-head-edge
 (let* ((env (ts-mp-env-at i pins prior)) (width (ts-ahead-width bank)))
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (member-equal pc '(44 45 46)) (member-equal bank '(:max :sum))
      (natp i) (< i (ts-scale-clocks pc)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at (1+ i) pins prior))
    (if (and (equal pc 46) (equal i 7) (equal bank :max) (equal probe head)) (ts-ahead-data bank width env)
         (ts-ahead-word bank width probe (ts-mp-state-at i pins prior))))))
 :hints (("Goal" :use (ts-hmax-entry-sized ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts
    (:instance ts-hmax-strobe (env (ts-mp-env-at i pins prior)))
    (:instance ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
       (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)) (n (ts-ahead-width bank))))
   :in-theory (union-theories '(ts-hmax-next-state ts-mp-env-at ts-ahead-width (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-hmax-index (implies (posp n) (equal (+ 1 (1- n)) n))))
(defthmd ts-hmax-the-head-maxima-and-sums-remain-unchanged-through-every-scaling-clock-before-the-maximum-store
 (let ((width (ts-ahead-width bank)))
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (member-equal pc '(44 45 46)) (member-equal bank '(:max :sum))
       (natp n) (<= n (ts-scale-clocks pc)) (or (not (equal pc 46)) (not (equal bank :max)) (<= n 7)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at n pins prior)) (ts-ahead-word bank width probe prior))))
 :hints (("Goal" :induct (ts-hraw-count n) :in-theory (union-theories '((:induction ts-hraw-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-hmax-head-edge (i (1- n)))) :in-theory (union-theories '(ts-hmax-index ts-scale-clocks natp posp zp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use (ts-hmax-base) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-hmax-the-eight-maximum-clocks-update-one-head-and-preserve-all-other-physical-maximum-and-sum-rows
 (let ((width (ts-ahead-width bank)))
 (implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at 8 pins prior))
      (if (and (equal bank :max) (equal probe head)) (ts-hmax-original head col prior) (ts-ahead-word bank width probe prior)))))
 :hints (("Goal" :use ((:instance ts-hmax-head-edge (pc 46) (i 7)) ts-hmax-the-signed-maximum-of-the-two-original-memory-words-reaches-the-store
    (:instance ts-hmax-the-head-maxima-and-sums-remain-unchanged-through-every-scaling-clock-before-the-maximum-store (pc 46) (n 7)))
  :in-theory (union-theories '(ts-ahead-width (:e ts-scale-clocks) (:e binary-+) (:e natp) (:e <) (:e member-equal) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
