; Recover the sum-of-squares updates and root radicand from the actual fitted datapath.
(in-package "SV")
(include-book "fitted-general-multiply" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Give each fitted clock a numerical meaning and transport its write into the following state.
(local (defthmd ts-ssm-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ssm-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-ssm-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-ssm-numeric-add
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env))) (equal (svex-eval (svex-call '+ (list x y)) env) (+ (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(defun ts-ssm-source-p (scale kind env)
 (case kind (:fetch (unsigned-byte-p 48 (svex-eval (ts-rms-ss nil nil) env)))
   (:hold-input (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
   (:acc (or scale (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))))
   (:hold-acc (unsigned-byte-p 64 (svex-eval (ts-norm-a "accumulator" nil) env)))
   (:add (and (unsigned-byte-p 64 (svex-eval (ts-norm-a "accumulator" nil) env))
              (unsigned-byte-p 64 (svex-eval (ts-norm-a "product" nil) env))))
   (otherwise (unsigned-byte-p 64 (svex-eval (ts-mp-mac nil) env)))))
(defun ts-ssm-destination (scale kind next)
 (case kind ((:fetch :hold-input) (ts-rms-ss t next))
    ((:acc :hold-acc) (ts-norm-a "accumulator" next))
    ((:add :hold-five :hold-six) (ts-mp-mac next))
    (otherwise (if scale (ts-mp-den t next) (ts-rms-ss nil next)))))
(defun ts-ssm-value (scale kind env)
 (case kind (:fetch (svex-eval (ts-rms-ss nil nil) env))
   (:hold-input (svex-eval (ts-rms-ss t nil) env))
   (:acc (if scale 10737 (loghead 64 (logext 48 (svex-eval (ts-rms-ss t nil) env)))))
   (:hold-acc (svex-eval (ts-norm-a "accumulator" nil) env))
   (:add (loghead 64 (+ (svex-eval (ts-norm-a "accumulator" nil) env) (svex-eval (ts-norm-a "product" nil) env))))
   ((:hold-five :hold-six) (svex-eval (ts-mp-mac nil) env))
   (otherwise (loghead 48 (svex-eval (ts-mp-mac nil) env)))))
(local (defthmd ts-ssm-clocked-mac
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-mp-mac nil) (ts-factor-rising-env p q prior))
                                  (svex-eval (ts-mp-mac t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-the-complete-mac-after-a-clock
     (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ssm-next-environment
 (implies (ts-qn-bits-p p)
  (equal (svex-eval (ts-ssm-destination scale kind nil) (ts-factor-rising-env p q prior))
         (svex-eval (ts-ssm-destination scale kind t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-ssm-destination ts-rms-ss ts-norm-a ts-mp-den
      ts-rad-a-physical-state-word-follows-one-clock ts-ssm-clocked-mac (:e ts-head-weight-path-compatible-p)
      (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-ssm-one-edge (scale kind checked name)
 `(local (defthmd ,name
   (let ((env (ts-qn-env p prior)))
    (implies (and (member-equal pc (ts-rms-sites ,scale)) (ts-factor-clock-p pc (ts-rms-age ,kind) env)
                  (ts-qn-bits-p p) (ts-ssm-source-p ,scale ,kind env))
      (equal (svex-eval (ts-ssm-destination ,scale ,kind nil) (ts-factor-rising-env p q prior))
             (ts-ssm-value ,scale ,kind env))))
   :hints (("Goal" :use ((:instance ,checked (env (ts-qn-env p prior)))
       (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-rms-sites ,scale))
           (age (ts-rms-age ,kind)) (env (ts-qn-env p prior)))
       (:instance ts-ssm-next-environment (scale ,scale) (kind ,kind)))
     :in-theory (union-theories '(ts-ssm-destination ts-ssm-value ts-ssm-source-p ts-rms-side ts-rms-enable ts-rms-age
       ts-product-clock-defined-size-makes-the-test-true ts-product-clock-defined-operands-make-the-guard-true
       ts-product-clock-defined-operands-p ts-ssm-numeric-add ts-ssm-numeric-sign ts-ssm-numeric-limit
       ts-row-eval-of-integer m5d-vg-all ts-ssm-eval-bitand unsigned-byte-p integer-range-p
       (:t logext) (:t loghead) (:e ts-rms-sites) (:e ts-rms-age) (:e integer-listp) (:e member-equal)
       (:e posp) (:e natp) (:e 4vec-bitand) (:e integerp) endp car-cons cdr-cons
       (:e consp) (:e car) (:e cdr) (:e endp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))))
(ts-ssm-one-edge t :fetch ts-rms-scale-fetch-released ts-ssm-scale-fetch-edge)
(ts-ssm-one-edge t :hold-input ts-rms-scale-hold-input-released ts-ssm-scale-hold-input-edge)
(ts-ssm-one-edge t :acc ts-rms-scale-acc-released ts-ssm-scale-acc-edge)
(ts-ssm-one-edge t :hold-acc ts-rms-scale-hold-acc-released ts-ssm-scale-hold-acc-edge)
(ts-ssm-one-edge t :add ts-rms-scale-add-released ts-ssm-scale-add-edge)
(ts-ssm-one-edge t :hold-five ts-rms-scale-hold-five-released ts-ssm-scale-hold-five-edge)
(ts-ssm-one-edge t :hold-six ts-rms-scale-hold-six-released ts-ssm-scale-hold-six-edge)
(ts-ssm-one-edge t :store ts-rms-scale-store-released ts-ssm-scale-store-edge)
(ts-ssm-one-edge nil :fetch ts-rms-squares-fetch-released ts-ssm-squares-fetch-edge)
(ts-ssm-one-edge nil :hold-input ts-rms-squares-hold-input-released ts-ssm-squares-hold-input-edge)
(ts-ssm-one-edge nil :acc ts-rms-squares-acc-released ts-ssm-squares-acc-edge)
(ts-ssm-one-edge nil :hold-acc ts-rms-squares-hold-acc-released ts-ssm-squares-hold-acc-edge)
(ts-ssm-one-edge nil :add ts-rms-squares-add-released ts-ssm-squares-add-edge)
(ts-ssm-one-edge nil :hold-five ts-rms-squares-hold-five-released ts-ssm-squares-hold-five-edge)
(ts-ssm-one-edge nil :hold-six ts-rms-squares-hold-six-released ts-ssm-squares-hold-six-edge)
(ts-ssm-one-edge nil :store ts-rms-squares-store-released ts-ssm-squares-store-edge)

; Name the eight clock environments and compose both instruction families.
(defun ts-ssm-window-p (n pc pins prior)
 (if (zp n) t (let ((i (1- n)))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))
        (ts-ssm-window-p i pc pins prior)))))
(local (defun ts-ssm-count (n) (if (zp n) 0 (1+ (ts-ssm-count (1- n))))))
(local (defthmd ts-ssm-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-ssm-count n) :in-theory (union-theories '((:induction ts-ssm-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ssm-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-ssm-following-environment
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-ssm-next-index-arithmetic) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-ssm-index-edge (scale kind i edge name)
 `(local (defthmd ,name
    (implies (and (member-equal pc (ts-rms-sites ,scale)) (ts-ssm-window-p 8 pc pins prior)
                  (ts-ssm-source-p ,scale ,kind (ts-mp-env-at ,i pins prior)))
       (equal (svex-eval (ts-ssm-destination ,scale ,kind nil) (ts-mp-env-at ,(1+ i) pins prior))
              (ts-ssm-value ,scale ,kind (ts-mp-env-at ,i pins prior))))
   :hints (("Goal" :use ((:instance ,edge (p (nth ,i pins)) (q (nth ,(1+ i) pins)) (prior (ts-mp-state-at ,i pins prior)))
                               (:instance ts-ssm-window-clock (n 8) (i ,i)) (:instance ts-ssm-following-environment (i ,i)))
       :in-theory (union-theories '(ts-mp-env-at (:e ts-rms-age) (:e binary-+) (:e natp) (:e <) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-ssm-index-edge t :fetch 0 ts-ssm-scale-fetch-edge ts-ssm-scale-fetch-index)
(ts-ssm-index-edge t :hold-input 1 ts-ssm-scale-hold-input-edge ts-ssm-scale-hold-input-index)
(ts-ssm-index-edge t :acc 2 ts-ssm-scale-acc-edge ts-ssm-scale-acc-index)
(ts-ssm-index-edge t :hold-acc 3 ts-ssm-scale-hold-acc-edge ts-ssm-scale-hold-acc-index)
(ts-ssm-index-edge t :add 4 ts-ssm-scale-add-edge ts-ssm-scale-add-index)
(ts-ssm-index-edge t :hold-five 5 ts-ssm-scale-hold-five-edge ts-ssm-scale-hold-five-index)
(ts-ssm-index-edge t :hold-six 6 ts-ssm-scale-hold-six-edge ts-ssm-scale-hold-six-index)
(ts-ssm-index-edge t :store 7 ts-ssm-scale-store-edge ts-ssm-scale-store-index)
(ts-ssm-index-edge nil :fetch 0 ts-ssm-squares-fetch-edge ts-ssm-squares-fetch-index)
(ts-ssm-index-edge nil :hold-input 1 ts-ssm-squares-hold-input-edge ts-ssm-squares-hold-input-index)
(ts-ssm-index-edge nil :acc 2 ts-ssm-squares-acc-edge ts-ssm-squares-acc-index)
(ts-ssm-index-edge nil :hold-acc 3 ts-ssm-squares-hold-acc-edge ts-ssm-squares-hold-acc-index)
(ts-ssm-index-edge nil :add 4 ts-ssm-squares-add-edge ts-ssm-squares-add-index)
(ts-ssm-index-edge nil :hold-five 5 ts-ssm-squares-hold-five-edge ts-ssm-squares-hold-five-index)
(ts-ssm-index-edge nil :hold-six 6 ts-ssm-squares-hold-six-edge ts-ssm-squares-hold-six-index)
(ts-ssm-index-edge nil :store 7 ts-ssm-squares-store-edge ts-ssm-squares-store-index)
(local (defthmd ts-ssm-raised-product
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-norm-a "product" nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-norm-a "product" t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-a ts-rad-a-physical-state-word-follows-one-clock
   (:e ts-head-weight-path-compatible-p) (:e natp) (:e cons)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ssm-index-product
 (implies (and (booleanp scale) (member-equal pc (ts-rms-sites scale)) (ts-ssm-window-p 8 pc pins prior)
               (ts-rms-input-p scale (ts-mp-env-at 2 pins prior)))
  (equal (svex-eval (ts-norm-a "product" nil) (ts-mp-env-at 4 pins prior))
   (loghead 64 (* (logext 47 (ts-rms-x scale (ts-mp-env-at 2 pins prior)))
                  (logext 33 (ts-rms-y scale (ts-mp-env-at 2 pins prior)))))))
 :hints (("Goal" :use ((:instance ts-rms-all-six-sites-multiply-the-physical-operands-on-consecutive-clocks
         (p (nth 2 pins)) (q (nth 3 pins)) (prior (ts-mp-state-at 2 pins prior)))
     (:instance ts-ssm-window-clock (n 8) (i 2)) (:instance ts-ssm-window-clock (n 8) (i 3))
     (:instance ts-ssm-following-environment (i 2)) (:instance ts-ssm-following-environment (i 3))
     (:instance ts-ssm-raised-product (p (nth 3 pins)) (q (nth 4 pins)) (prior (ts-mp-state-at 3 pins prior))))
   :in-theory (union-theories '(ts-mp-env-at (:e binary-+) (:e natp) (:e <) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-ssm-scalar-arithmetic
 (implies (unsigned-byte-p 37 ss)
   (let* ((v (logext 16 x)) (a (logext 47 ss)) (b (loghead 64 (logext 48 ss)))
          (square (loghead 64 (* (logext 47 v) (logext 33 v)))) (scaled (loghead 64 (* a 256))))
     (and (unsigned-byte-p 48 ss) (unsigned-byte-p 64 b)
          (unsigned-byte-p 64 square) (unsigned-byte-p 64 scaled)
          (equal (loghead 48 (loghead 64 (+ b square))) (+ ss (* v v)))
          (equal (loghead 48 (loghead 64 (+ 10737 scaled))) (+ 10737 (* ss 256))))))
 :rule-classes nil))
(local (defthmd ts-ssm-arm-word-is-sized
 (unsigned-byte-p 64 (loghead 64 value))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(defmacro ts-ssm-at (i form) `(svex-eval ,form (ts-mp-env-at ,i pins prior)))
(defun ts-ssm-entry-ss (pins prior) (svex-eval (ts-rms-ss nil nil) (ts-mp-env-at 0 pins prior)))
(defun ts-ssm-activation (pins prior) (svex-eval (ts-factor-x) (ts-mp-env-at 2 pins prior)))

(defthmd ts-ssm-accumulation-adds-the-issued-activation-square
 (let ((ss (ts-ssm-entry-ss pins prior)) (x (ts-ssm-activation pins prior)))
  (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior)
     (unsigned-byte-p 37 ss) (unsigned-byte-p 16 x))
    (equal (ts-ssm-at 8 (ts-rms-ss nil nil))
           (+ ss (* (logext 16 x) (logext 16 x))))))
 :hints (("Goal" :use (ts-ssm-squares-fetch-index ts-ssm-squares-hold-input-index ts-ssm-squares-acc-index ts-ssm-squares-hold-acc-index ts-ssm-squares-add-index ts-ssm-squares-hold-five-index ts-ssm-squares-hold-six-index ts-ssm-squares-store-index
        (:instance ts-ssm-arm-word-is-sized (value (+ (ts-ssm-at 4 (ts-norm-a "accumulator" nil)) (ts-ssm-at 4 (ts-norm-a "product" nil)))))
        (:instance ts-ssm-index-product (scale nil))
        (:instance ts-ssm-scalar-arithmetic (ss (ts-ssm-entry-ss pins prior)) (x (ts-ssm-activation pins prior))))
   :in-theory (union-theories '(ts-ssm-entry-ss ts-ssm-activation ts-ssm-source-p ts-ssm-value ts-ssm-destination
      ts-rms-input-p ts-rms-x ts-rms-y bitops::unsigned-byte-p-of-loghead
      (:e nfix) (:e <) (:e booleanp) (:e unsigned-byte-p) (:e logext) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ssm-scaling-writes-the-exact-root-radicand
 (let ((ss (ts-ssm-entry-ss pins prior)))
  (implies (and (member-equal pc (ts-rms-sites t)) (ts-ssm-window-p 8 pc pins prior)
     (unsigned-byte-p 37 ss))
    (equal (ts-ssm-at 8 (ts-mp-den t nil))
           (+ 10737 (* ss 256)))))
 :hints (("Goal" :use (ts-ssm-scale-fetch-index ts-ssm-scale-hold-input-index ts-ssm-scale-acc-index ts-ssm-scale-hold-acc-index ts-ssm-scale-add-index ts-ssm-scale-hold-five-index ts-ssm-scale-hold-six-index ts-ssm-scale-store-index
        (:instance ts-ssm-arm-word-is-sized (value (+ (ts-ssm-at 4 (ts-norm-a "accumulator" nil)) (ts-ssm-at 4 (ts-norm-a "product" nil)))))
        (:instance ts-ssm-index-product (scale t))
        (:instance ts-ssm-scalar-arithmetic (ss (ts-ssm-entry-ss pins prior)) (x (ts-ssm-activation pins prior))))
   :in-theory (union-theories '(ts-ssm-entry-ss ts-ssm-activation ts-ssm-source-p ts-ssm-value ts-ssm-destination
      ts-rms-input-p ts-rms-x ts-rms-y bitops::unsigned-byte-p-of-loghead
      (:e nfix) (:e <) (:e booleanp) (:e unsigned-byte-p) (:e logext) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Trace the squared operand back to the addressed 16 bits of physical entry RAM.
(defun ts-ssx-enabled (age)
 (if (equal age 0) (m5d-vg-all (list (ts-gm-clock (ts-rms-sites nil) 0) (ts-head-clock-sized 6 (ts-gain-row))))
    (ts-gm-clock (ts-rms-sites nil) age)))
(defun ts-ssx-physical-control (age address actual)
 (ts-qd-selected (ts-ssx-enabled age)
   (if address (if actual (ts-x-base) (ts-x-address)) (if actual (ts-x-enable) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-ssx-physical-control 0 t t) (ts-ssx-physical-control 0 t nil) ts-ssx-the-read-bit-address-is-the-normalization-row-times-sixteen)
(ts-factor-compare (ts-ssx-physical-control 0 nil t) (ts-ssx-physical-control 0 nil nil) ts-ssx-the-row-entry-asserts-memory-read)
(ts-factor-compare (ts-ssx-physical-control 1 nil t) (ts-ssx-physical-control 1 nil nil) ts-ssx-the-next-clock-clears-memory-read)

; Interpret the structural read as a word-valued operation.
(local (defthmd ts-ssx-six-bit-limit-is-identity
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-ssx-the-sized-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-x-address) env) (* 16 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env))))
    :in-theory (union-theories '(ts-x-address ts-row-eval-constant-width-concat ts-ssx-six-bit-limit-is-identity ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ssx-physical-read-control
 (implies (and (equal (svex-eval (ts-ssx-enabled 0) env) 1) (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)))
    (and (equal (svex-eval (ts-x-enable) env) 1) (equal (svex-eval (ts-x-base) env) (* 16 (svex-eval (ts-gain-row) env)))))
 :hints (("Goal" :use (ts-ssx-the-read-bit-address-is-the-normalization-row-times-sixteen ts-ssx-the-row-entry-asserts-memory-read
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ssx-enabled 0)) (rhs (ts-x-address)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ssx-enabled 0)) (rhs (ts-x-base)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ssx-enabled 0)) (rhs (ts-x-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ssx-enabled 0)) (rhs 1)))
   :in-theory (union-theories '(ts-ssx-physical-control ts-qd-selected ts-ssx-the-sized-row-offset ts-row-eval-of-integer (:e integerp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ssx-physical-hold-control
 (implies (equal (svex-eval (ts-ssx-enabled 1) env) 1) (equal (svex-eval (ts-x-enable) env) 0))
 :hints (("Goal" :use (ts-ssx-the-next-clock-clears-memory-read
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ssx-enabled 1)) (rhs (ts-x-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ssx-enabled 1)) (rhs 0)))
   :in-theory (union-theories '(ts-ssx-physical-control ts-qd-selected ts-row-eval-of-integer (:e integerp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ssx-a-qualified-bank-read-loads-the-actual-addressed-activation
 (let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (equal (svex-eval (ts-ssx-enabled 0) env) 1))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env)))))
 :hints (("Goal" :use (ts-ssx-physical-read-control ts-x-sixteen-output-bits-come-from-the-physical-read-lanes
      (:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env)))
      (:instance ts-head-activation-read-ignores-padding-at-a-valid-column (col (svex-eval (ts-gain-row) env)) (word (svex-eval (ts-x-storage nil) env)))
      (:instance ts-row-read-lanes-form-selected-slice (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable)) (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '(ts-x-lanes ts-x-framed ts-row-eval-constant-width-concat ts-row-eval-of-integer svex-eval-of-quoted
             (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp (:e bitp) (:e unsigned-byte-p) fix acl2::unicity-of-0 acl2::commutativity-of-+  (:e integerp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ssx-a-qualified-hold-retains-all-sixteen-read-bits
 (implies (equal (svex-eval (ts-ssx-enabled 1) env) 1) (equal (svex-eval (ts-x-out t) env) (svex-eval (ts-x-out nil) env)))
 :hints (("Goal" :use (ts-x-sixteen-output-bits-come-from-the-physical-read-lanes ts-ssx-physical-hold-control
    (:instance ts-head-activation-disabled-lanes-hold-without-address (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable))
           (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '(ts-x-lanes ts-x-out ts-launch-word ts-x-qreg s14-public-limit-term ts-row-eval-constant-width-concat
        ts-row-eval-of-integer ts-head-activation-concat-zero-cuts-low-sixteen (:e natp) (:e integerp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ssx-storage-is-the-physical-state-binding
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ssx-read-output-follows-one-physical-clock
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-x-out nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-x-out t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
     (name '("core" "x_mem_x_mem_0_0_s" . "bp_reg_sync")) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-x-out ts-launch-word
       s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
       svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp)
       mv-nth car-cons cdr-cons (:e natp) (:e integerp) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix)
       (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-ssx-two-physical-clocks-deliver-the-addressed-ram-cell
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
       (unsigned-byte-p 6 (svex-eval (ts-gain-row) read))
       (equal (svex-eval (ts-ssx-enabled 0) read) 1)
       (equal (svex-eval (ts-ssx-enabled 1) hold) 1))
     (equal (svex-eval (ts-factor-x) issue) (ts-x-word (svex-eval (ts-gain-row) read) prior))))
 :hints (("Goal" :use (ts-ssx-read-output-follows-one-physical-clock
   (:instance ts-ssx-read-output-follows-one-physical-clock (p q) (q r) (prior (ts-row-state-after prior p)))
   (:instance ts-ssx-a-qualified-bank-read-loads-the-actual-addressed-activation (env (ts-qn-env p prior)))
   (:instance ts-ssx-a-qualified-hold-retains-all-sixteen-read-bits (env (ts-factor-rising-env p q prior))))
   :in-theory (union-theories '(ts-x-word ts-ssx-storage-is-the-physical-state-binding ts-factor-rising-env
      ts-factor-x ts-x-out (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-ssx-window-enables-its-memory-reader
 (let ((read (ts-mp-env-at 0 pins prior)) (hold (ts-mp-env-at 1 pins prior)))
  (implies (and (ts-ssm-window-p 8 pc pins prior) (member-equal pc (ts-rms-sites nil))
            (unsigned-byte-p 6 (svex-eval (ts-gain-row) read)))
    (and (equal (svex-eval (ts-ssx-enabled 0) read) 1)
         (equal (svex-eval (ts-ssx-enabled 1) hold) 1))))
 :hints (("Goal" :use ((:instance ts-ssm-window-clock (n 8) (i 0)) (:instance ts-ssm-window-clock (n 8) (i 1))
     (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-rms-sites nil)) (age 0) (env (ts-mp-env-at 0 pins prior)))
     (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-rms-sites nil)) (age 1) (env (ts-mp-env-at 1 pins prior))))
  :in-theory (union-theories '(ts-ssx-enabled ts-product-clock-defined-size-makes-the-test-true
     m5d-vg-all ts-ssm-eval-bitand ts-row-eval-of-integer (:e ts-rms-sites) (:e integer-listp) (:e natp) (:e integerp)
     (:e <) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ssx-the-squared-activation-is-the-addressed-cell-of-entry-ram
 (let ((row (svex-eval (ts-gain-row) (ts-mp-env-at 0 pins prior))))
  (implies (and (ts-ssm-window-p 8 pc pins prior) (member-equal pc (ts-rms-sites nil)) (unsigned-byte-p 6 row))
      (equal (ts-ssm-activation pins prior) (ts-x-word row prior))))
 :hints (("Goal" :use (ts-ssx-window-enables-its-memory-reader
    (:instance ts-ssm-window-clock (n 8) (i 0)) (:instance ts-ssm-window-clock (n 8) (i 1))
    (:instance ts-ssx-two-physical-clocks-deliver-the-addressed-ram-cell (p (nth 0 pins)) (q (nth 1 pins)) (r (nth 2 pins))))
   :in-theory (union-theories '(ts-ssm-activation ts-mp-env-at ts-mp-state-at ts-factor-rising-env
       (:e zp) (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ssx-an-eight-clock-accumulation-adds-the-square-of-the-addressed-activation
 (let* ((row (svex-eval (ts-gain-row) (ts-mp-env-at 0 pins prior)))
        (word (ts-x-word row prior)) (v (logext 16 word)) (ss (ts-ssm-entry-ss pins prior)))
  (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 16 word) (unsigned-byte-p 37 ss))
    (equal (svex-eval (ts-rms-ss nil nil) (ts-mp-env-at 8 pins prior)) (+ ss (* v v)))))
 :hints (("Goal" :use (ts-ssm-accumulation-adds-the-issued-activation-square ts-ssx-the-squared-activation-is-the-addressed-cell-of-entry-ram)
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
