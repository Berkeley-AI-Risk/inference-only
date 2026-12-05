; Prove the trained final normalization gain actually reaches the fitted multiply and activation write.
(in-package "SV")
(include-book "fitted-normalization-factors" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check bank 15, the offset within it, the output selection, and the ten physical initializer planes.
(defun ts-gain-row () (ts-launch-observe :row))
(defun ts-gain-enabled (age)
 (m5d-vg-all (list (ts-factor-cursor 94 age)
     (m5d-vg-test '=== (ts-launch-observe :layer) 0)
     (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-gain-port (age kind actual)
 (ts-qd-selected (ts-gain-enabled age)
  (case kind
   (:address (if actual (ts-head-weight-read-address) (svex-call '+ (list 14208 (ts-gain-row)))))
   (:enable (if actual (ts-head-weight-read-enable 15) (if (equal age 0) 1 0)))
   (:selector (if actual (ts-head-weight-selector t) (if (equal age 0) 15 (ts-head-weight-selector nil)))))))
(ts-factor-compare (ts-gain-port 0 :address t) (ts-gain-port 0 :address nil) ts-gain-the-normalization-read-selects-the-final-gain-offset)
(ts-factor-compare (ts-gain-port 0 :enable t) (ts-gain-port 0 :enable nil) ts-gain-the-normalization-read-enables-bank-fifteen)
(ts-factor-compare (ts-gain-port 0 :selector t) (ts-gain-port 0 :selector nil) ts-gain-the-normalization-read-selects-bank-fifteen)
(ts-factor-compare (ts-gain-port 1 :enable t) (ts-gain-port 1 :enable nil) ts-gain-the-hold-clock-disables-the-bank-read)
(ts-factor-compare (ts-gain-port 1 :selector t) (ts-gain-port 1 :selector nil) ts-gain-the-hold-clock-retains-the-selected-bank)
(defun ts-gain-selected (actual)
 (let ((en (m5d-vg-all (list (m5d-vg-test '=== (ts-head-weight-selector nil) 15) (ts-head-clock-sized 10 (ts-head-weight-bank-word 15))))))
  (ts-qd-selected en (if actual (ts-head-arithmetic-field :weight) (ts-head-weight-bank-word 15)))))
(ts-factor-compare (ts-gain-selected t) (ts-gain-selected nil) ts-gain-the-selected-last-bank-drives-the-arithmetic-weight-port)
(assert-event (ts-head-weight-bank-layout-matches-p 15))

; Compare the clocked output of the fitted bank with the final 64 words of its authenticated planes.
(defun ts-gain-plane (bit)
 (loghead 64 (logtail 14208 (nth bit (nth 15 *s14-native-w10*)))))
(defun ts-gain-model-expressions (n base row)
 (if (zp n) nil
   (cons (svex-call 'partsel (list row 1 (ts-gain-plane base))) (ts-gain-model-expressions (1- n) (1+ base) row))))
(defun ts-gain-model-word ()
 (ts-row-pack-bits (ts-gain-model-expressions 10 0 (s14-public-limit-term 6 (ts-gain-row)))))
(defun ts-gain-bank-output (age actual)
 (ts-qd-selected (ts-gain-enabled age)
  (if actual (ts-head-weight-bank-clock 15) (if (equal age 0) (ts-gain-model-word) (ts-head-weight-bank-word 15)))))
(ts-factor-compare (ts-gain-bank-output 0 t) (ts-gain-bank-output 0 nil) ts-gain-reading-the-final-coefficient-loads-the-trained-plane-bits)
(ts-factor-compare (ts-gain-bank-output 1 t) (ts-gain-bank-output 1 nil) ts-gain-the-literal-bank-holds-the-fetched-coefficient)

; Interpret the ten plane bits and check all 64 signed values against the fixed trained model.
(defun ts-gain-gather (n base row)
 (if (zp n) 0
   (logapp 1 (loghead 1 (logtail (nfix row) (ts-gain-plane base))) (ts-gain-gather (1- n) (1+ base) row))))
(defun ts-gain-trained-words () (nthcdr 259968 (s14-fixed-weight-words)))
(defun ts-gain-table-correct-p (n)
 (if (zp n) t
   (let ((i (1- n))) (and (equal (logext 10 (ts-gain-gather 10 0 i)) (nth i (ts-gain-trained-words))) (ts-gain-table-correct-p i)))))
(assert-event (and (equal (len (ts-gain-trained-words)) 64) (ts-gain-table-correct-p 64)))
(local (defthmd ts-gain-table-pointwise
 (implies (and (natp i) (natp n) (< i n) (ts-gain-table-correct-p n))
    (equal (logext 10 (ts-gain-gather 10 0 i)) (nth i (ts-gain-trained-words))))
 :hints (("Goal" :induct (ts-gain-table-correct-p n) :in-theory (union-theories '((:induction ts-gain-table-correct-p) ts-gain-table-correct-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-lookup-fits
 (implies (natp n) (unsigned-byte-p n (ts-gain-gather n base row)))
 :hints (("Goal" :induct (ts-gain-gather n base row) :in-theory (e/d (ts-gain-gather bitops::unsigned-byte-p-of-logapp)
      (ts-gain-plane logapp logtail loghead (tau-system)))))))
(defthmd ts-gain-the-last-sixty-four-physical-rom-words-are-the-trained-normalization-gains
 (implies (unsigned-byte-p 6 i)
      (and (unsigned-byte-p 10 (ts-gain-gather 10 0 i)) (equal (logext 10 (ts-gain-gather 10 0 i)) (nth (+ 259968 i) (s14-fixed-weight-words)))))
 :hints (("Goal" :use ((:instance ts-gain-table-pointwise (n 64)) (:instance ts-gain-lookup-fits (n 10) (base 0) (row i))
             (:instance acl2::nth-of-nthcdr (acl2::n i) (acl2::m 259968) (x (s14-fixed-weight-words))))
   :in-theory (union-theories '(ts-gain-trained-words commutativity-of-+ unsigned-byte-p integer-range-p natp nfix (:e ts-gain-table-correct-p) (:e <) (:e natp) (:e expt) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-gain-svex-extracts-one-plane-bit
 (implies (and (natp (svex-eval row env)) (integerp image))
    (equal (svex-eval (svex-call 'partsel (list row 1 image)) env)
           (loghead 1 (logtail (svex-eval row env) image))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (defthmd ts-gain-concat-two-known-words
 (implies (and (integerp lo) (integerp hi)) (equal (4vec-concat 1 lo hi) (logapp 1 lo hi)))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec)))))
(local (defthmd ts-gain-gather-integer (integerp (ts-gain-gather n base row))
 :hints (("Goal" :induct (ts-gain-gather n base row) :in-theory (union-theories '((:induction ts-gain-gather) ts-gain-gather (:t logapp) (:e integerp)) (theory 'minimal-theory))))))
(local (defthmd ts-gain-evaluating-the-physical-plane-bits
 (implies (natp (svex-eval row env))
     (equal (svex-eval (ts-row-pack-bits (ts-gain-model-expressions n base row)) env) (ts-gain-gather n base (svex-eval row env))))
 :hints (("Goal" :induct (ts-gain-model-expressions n base row)
   :in-theory (union-theories '((:induction ts-gain-model-expressions) ts-gain-model-expressions ts-row-pack-bits ts-gain-gather ts-gain-gather-integer
     ts-gain-svex-extracts-one-plane-bit ts-gain-concat-two-known-words ts-row-eval-constant-width-concat ts-row-eval-of-integer
     (:t ts-gain-plane) (:t loghead) (:t logapp) nfix natp endp car-cons cdr-cons (:e consp) (:e endp) (:e natp) (:e integerp) (:e equal))
        (theory 'minimal-theory))))))

; Carry the ten bank registers and their selector across actual fitted rising edges.
(local (defthmd ts-gain-eval-register
  (equal (svex-eval (ts-head-weight-old path) env)
         (svex-env-lookup (s14-public-register-key path) env))
  :hints (("Goal" :in-theory (enable ts-head-weight-old svex-eval)))))

(local (defthmd ts-gain-register-after-physical-clock
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-weight-path-compatible-p path))
             (equal (svex-eval (ts-head-weight-old path) after)
                    (svex-eval (ts-row-fitted-state-form path) before))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name path)))
           :in-theory (union-theories '(ts-row-edge-env s14-public-base-env ts-row-state-after
                                        ts-head-weight-path-compatible-p ts-gain-eval-register
                                        ts-row-lookup-of-binding
                                        svex-env-lookup-of-append svar-fix-when-svar-p
                                        car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-gain-packed-after-physical-clock
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-weight-paths-compatible-p paths))
             (equal (svex-eval (ts-head-weight-packed-registers paths nil) after)
                    (svex-eval (ts-head-weight-packed-registers paths t) before))))
  :hints (("Goal" :induct (ts-head-weight-paths-compatible-p paths)
           :in-theory (union-theories '(ts-head-weight-paths-compatible-p ts-head-weight-packed-registers
                                        ts-gain-register-after-physical-clock
                                        ts-row-eval-constant-width-concat
                                        ts-row-eval-of-integer car-cons cdr-cons endp (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors)))))


(defthmd ts-gain-the-last-bank-and-selector-follow-the-physical-clock
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (ts-qn-bits-p p)
  (and (equal (svex-eval (ts-head-weight-bank-word 15) next) (svex-eval (ts-head-weight-bank-clock 15) env))
       (equal (svex-eval (ts-head-weight-selector nil) next) (svex-eval (ts-head-weight-selector t) env)))))
 :hints (("Goal" :use ((:instance ts-gain-packed-after-physical-clock (paths (ts-head-weight-register-paths 10 15 0))
      (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-head-weight-next-edge-observes-bank-and-selector-updates (bank 0) (rst (car p)) (rx (cadr p))
        (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-qn-bits-p ts-factor-rising-env ts-qn-env ts-row-state-after car-cons cdr-cons
       (:e ts-head-weight-register-paths) (:e ts-head-weight-paths-compatible-p) (:e ts-head-weight-packed-registers)
       (:e ts-head-weight-bank-word) (:e ts-head-weight-bank-clock) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Relate the load and hold gates to the read and issue operands.
(local (defthmd ts-gain-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-gain-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-gain-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-gain-known-equality m5d-vg-all ts-gain-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(defun ts-gain-clock-p (age env)
 (and (ts-factor-clock-p 94 age env) (equal (svex-eval (ts-launch-observe :layer) env) 0) (unsigned-byte-p 6 (svex-eval (ts-gain-row) env))))
(local (defthmd ts-gain-eligible-clock-enables-the-checked-ports
 (implies (and (natp age) (ts-gain-clock-p age env)) (equal (svex-eval (ts-gain-enabled age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-gain-clock-p ts-gain-enabled ts-gain-cursor-value ts-gain-known-equality
   m5d-vg-all ts-gain-eval-bitand ts-row-eval-of-integer ts-product-clock-defined-size-makes-the-test-true
   (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-known-row-numeric-limit
 (implies (unsigned-byte-p 6 (svex-eval form env))
    (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-gain-word-numeric
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env))
    (equal (svex-eval (ts-gain-model-word) env) (ts-gain-gather 10 0 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-gain-model-word ts-gain-evaluating-the-physical-plane-bits
               ts-gain-known-row-numeric-limit natp unsigned-byte-p integer-range-p (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-mux-selectable
 (let ((test (m5d-vg-all (list (m5d-vg-test '=== (ts-head-weight-selector nil) 15) (ts-head-clock-sized 10 (ts-head-weight-bank-word 15))))))
 (implies (and (equal (svex-eval (ts-head-weight-selector nil) env) 15) (unsigned-byte-p 10 (svex-eval (ts-head-weight-bank-word 15) env)))
     (equal (svex-eval test env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-gain-known-equality m5d-vg-all ts-gain-eval-bitand ts-row-eval-of-integer ts-product-clock-defined-size-makes-the-test-true
   (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-gain-the-selected-coefficient-reaches-the-normalization-multiplier
 (implies (and (equal (svex-eval (ts-head-weight-selector nil) env) 15) (unsigned-byte-p 10 (svex-eval (ts-head-weight-bank-word 15) env)))
    (equal (svex-eval (ts-head-arithmetic-field :weight) env) (svex-eval (ts-head-weight-bank-word 15) env)))
 :hints (("Goal" :use (ts-gain-mux-selectable ts-gain-the-selected-last-bank-drives-the-arithmetic-weight-port
  (:instance ts-probability-true-guard-selects-the-expression (en (m5d-vg-all (list (m5d-vg-test '=== (ts-head-weight-selector nil) 15) (ts-head-clock-sized 10 (ts-head-weight-bank-word 15)))))
           (rhs (ts-head-arithmetic-field :weight)))
  (:instance ts-probability-true-guard-selects-the-expression (en (m5d-vg-all (list (m5d-vg-test '=== (ts-head-weight-selector nil) 15) (ts-head-clock-sized 10 (ts-head-weight-bank-word 15)))))
           (rhs (ts-head-weight-bank-word 15))))
  :in-theory (union-theories '(ts-gain-selected ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-gain-hardware-at-age-0
 (implies (ts-gain-clock-p 0 env)
    (and (equal (svex-eval (ts-head-weight-bank-clock 15) env) (ts-gain-gather 10 0 (svex-eval (ts-gain-row) env)))
         (equal (svex-eval (ts-head-weight-selector t) env) 15)))
 :hints (("Goal" :use ( ts-gain-reading-the-final-coefficient-loads-the-trained-plane-bits
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs (ts-head-weight-bank-clock 15)))
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs (ts-gain-model-word)))
ts-gain-the-normalization-read-selects-bank-fifteen
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs (ts-head-weight-selector t)))
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs 15))
     (:instance ts-gain-eligible-clock-enables-the-checked-ports (age 0)))
  :in-theory (union-theories '(ts-gain-port ts-gain-bank-output ts-qd-selected ts-gain-word-numeric ts-gain-clock-p ts-row-eval-of-integer
     (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-hardware-at-age-1
 (implies (ts-gain-clock-p 1 env)
    (and (equal (svex-eval (ts-head-weight-bank-clock 15) env) (svex-eval (ts-head-weight-bank-word 15) env))
         (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-head-weight-selector nil) env))))
 :hints (("Goal" :use ( ts-gain-the-literal-bank-holds-the-fetched-coefficient
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 1)) (rhs (ts-head-weight-bank-clock 15)))
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 1)) (rhs (ts-head-weight-bank-word 15)))
ts-gain-the-hold-clock-retains-the-selected-bank
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 1)) (rhs (ts-head-weight-selector t)))
(:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 1)) (rhs (ts-head-weight-selector nil)))
     (:instance ts-gain-eligible-clock-enables-the-checked-ports (age 1)))
  :in-theory (union-theories '(ts-gain-port ts-gain-bank-output ts-qd-selected ts-gain-word-numeric ts-gain-clock-p ts-row-eval-of-integer
     (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

; Follow the read and hold through to the signed coefficient on the issue edge.
(local (defthmd ts-gain-read-clock-installs-the-literal-word
 (let ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)))
 (implies (and (ts-qn-bits-p p) (ts-gain-clock-p 0 read))
    (and (equal (svex-eval (ts-head-weight-bank-word 15) hold) (ts-gain-gather 10 0 (svex-eval (ts-gain-row) read)))
         (equal (svex-eval (ts-head-weight-selector nil) hold) 15))))
 :hints (("Goal" :use (ts-gain-the-last-bank-and-selector-follow-the-physical-clock (:instance ts-gain-hardware-at-age-0 (env (ts-qn-env p prior))))
         :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-hold-clock-preserves-the-literal-word
 (let ((hold (ts-qn-env p prior)) (issue (ts-factor-rising-env p q prior)))
 (implies (and (ts-qn-bits-p p) (ts-gain-clock-p 1 hold))
    (and (equal (svex-eval (ts-head-weight-bank-word 15) issue) (svex-eval (ts-head-weight-bank-word 15) hold))
         (equal (svex-eval (ts-head-weight-selector nil) issue) (svex-eval (ts-head-weight-selector nil) hold)))))
 :hints (("Goal" :use (ts-gain-the-last-bank-and-selector-follow-the-physical-clock (:instance ts-gain-hardware-at-age-1 (env (ts-qn-env p prior))))
         :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-gain-two-fitted-clocks-deliver-the-trained-normalization-coefficient
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))) (row (svex-eval (ts-gain-row) read))
        (word (svex-eval (ts-head-arithmetic-field :weight) issue)))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-gain-clock-p 0 read) (ts-gain-clock-p 1 hold))
    (and (equal word (ts-gain-gather 10 0 row)) (unsigned-byte-p 10 word)
         (equal (logext 10 word) (nth (+ 259968 row) (s14-fixed-weight-words))))))
 :hints (("Goal" :use (ts-gain-read-clock-installs-the-literal-word
       (:instance ts-gain-hold-clock-preserves-the-literal-word (p q) (q r) (prior (ts-row-state-after prior p)))
       (:instance ts-gain-the-selected-coefficient-reaches-the-normalization-multiplier (env (ts-factor-rising-env q r (ts-row-state-after prior p))))
       (:instance ts-gain-the-last-sixty-four-physical-rom-words-are-the-trained-normalization-gains (i (svex-eval (ts-gain-row) (ts-qn-env p prior)))))
   :in-theory (union-theories '(ts-gain-clock-p ts-factor-rising-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-gain-cursor-supplies-row-and-layer
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env))
      (equal (nth 4 (ts-body-state env)) (svex-eval (ts-gain-row) env))
      (equal (nth 7 (ts-body-state env)) (svex-eval (ts-launch-observe :layer) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e equal) (:e binary-+) (:e zp) (:e car) (:e cdr) (:e consp) (:e endp))
                                (theory 'minimal-theory))))))
(local (defthmd ts-gain-alignment-qualifies-the-bank-clock
 (let ((env (ts-qn-env p prior)))
 (implies (and (member-equal i '(0 1)) (unsigned-byte-p 6 row) (ts-nw-aligned-p i row pos p prior) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-gain-clock-p i env) (equal (svex-eval (ts-gain-row) env) row))))
 :hints (("Goal" :cases ((eq i 0)) :use ((:instance ts-gain-cursor-supplies-row-and-layer (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-nw-aligned-p ts-frame-stop-state ts-frame-coordinate ts-gain-clock-p ts-factor-clock-p member-equal nth
      car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e <) (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; Use the single normalization row entry to establish the gain read and remove the gain-port hypothesis.
(local (defthmd ts-gain-a-run-supplies-the-first-two-clocks
 (let* ((p (car pins)) (q (cadr pins)) (read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)))
 (implies (and (consp pins) (consp (cdr pins)) (ts-run-contacts-p pins prior))
     (and (ts-qn-bits-p p) (ts-qn-bits-p q) (equal (svex-eval (ts-control-cancel-form) read) 0)
          (ts-engine-ready-p read) (equal (svex-eval (ts-control-cancel-form) hold) 0))))
 :hints (("Goal" :expand ((ts-run-contacts-p pins prior) (ts-run-contacts-p (cdr pins) (ts-row-state-after prior (car pins))))
   :in-theory (union-theories '(ts-qn-bits-p ts-qn-env ts-factor-rising-env endp car-cons cdr-cons (:e endp) (:e consp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-first-two-coordinates
 (let ((p (car pins)) (q (cadr pins)))
 (implies (and (consp pins) (consp (cdr pins)) (ts-run-contacts-p pins prior) (ts-nw-aligned-p 0 row pos p prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
      (and (ts-gain-clock-p 0 (ts-qn-env p prior))
           (equal (svex-eval (ts-gain-row) (ts-qn-env p prior)) row)
           (ts-gain-clock-p 1 (ts-factor-rising-env p q prior)))))
 :hints (("Goal" :use (ts-gain-a-run-supplies-the-first-two-clocks
   (:instance ts-nw-one-real-clock-advances-the-row-and-divider-together (slot 0) (pin (car pins)) (future (cadr pins)))
   (:instance ts-gain-alignment-qualifies-the-bank-clock (i 0) (p (car pins)))
   (:instance ts-gain-alignment-qualifies-the-bank-clock (i 1) (p (cadr pins)) (prior (ts-row-state-after prior (car pins)))))
    :in-theory (union-theories '(ts-factor-rising-env (:e ts-frame-slot-p) (:e member-equal) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-index-two-is-the-next-issue-clock
 (implies (and (consp pins) (consp (cdr pins)) (consp (cddr pins)))
  (equal (ts-mp-env-at 2 pins prior) (ts-factor-rising-env (cadr pins) (caddr pins) (ts-row-state-after prior (car pins)))))
 :hints (("Goal" :expand ((:free (xs) (nth 2 xs)) (:free (xs) (nth 1 xs)) (:free (xs) (nth 0 xs)) (ts-mp-state-at 2 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env nth endp (:e binary-+) (:e zp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gain-three-clocks-exist-in-a-row
 (implies (ts-nw-layout-p parts) (let ((pins (ts-nw-prep parts))) (and (consp pins) (consp (cdr pins)) (consp (cddr pins)))))
 :hints (("Goal" :use (ts-nw-the-normalization-preparation-uses-144-clocks)
   :expand ((len (ts-nw-prep parts)) (len (cdr (ts-nw-prep parts))) (len (cddr (ts-nw-prep parts))))
   :in-theory (union-theories '(endp (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-gain-the-reached-row-issues-its-own-trained-normalization-coefficient
 (let* ((pins (ts-nw-prep parts)) (word (svex-eval (ts-head-arithmetic-field :weight) (ts-mp-env-at 2 pins prior))))
 (implies (and (ts-nw-layout-p parts) (ts-run-contacts-p pins prior) (ts-nw-aligned-p 0 row pos (car pins) prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
          (and (unsigned-byte-p 10 word) (equal word (ts-gain-gather 10 0 row)) (equal (logext 10 word) (nth (+ 259968 row) (s14-fixed-weight-words))))))
 :hints (("Goal" :use (ts-gain-three-clocks-exist-in-a-row (:instance ts-gain-first-two-coordinates (pins (ts-nw-prep parts)))
      (:instance ts-gain-a-run-supplies-the-first-two-clocks (pins (ts-nw-prep parts)))
      (:instance ts-gain-two-fitted-clocks-deliver-the-trained-normalization-coefficient (p (car (ts-nw-prep parts)))
                    (q (cadr (ts-nw-prep parts))) (r (caddr (ts-nw-prep parts)))))
   :in-theory (union-theories '(ts-gain-index-two-is-the-next-issue-clock) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-gain-scaled-activation (row parts prior)
 (* 512 (* (logext 16 (svex-eval (ts-factor-x) (ts-mp-env-at 2 (ts-nw-prep parts) prior)))
           (nth (+ 259968 row) (s14-fixed-weight-words)))))
(defun ts-gain-reference-activation (row parts prior)
 (loghead 16 (acl2::tp-value :sat (list (list :a (acl2::tp-value :div (list (list :immediate (ts-gain-scaled-activation row parts prior))
                    (list :immediate (ts-mp-denominator parts prior)))))))))
(defthmd ts-gain-the-reached-normalization-row-uses-the-trained-gain-directly-from-fixed-rom
 (let ((prep (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (equal (len clip) 8) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior))
        (unsigned-byte-p 16 (svex-eval (ts-factor-x) (ts-mp-env-at 2 prep prior)))
        (unsigned-byte-p 47 (ts-mp-denominator parts prior)) (posp (ts-mp-denominator parts prior)))
   (equal (ts-head-activation-column-word probe (ts-frame-next-row clip prep prior))
          (if (equal probe row) (ts-gain-reference-activation row parts prior) (ts-head-activation-column-word probe prior)))))
 :hints (("Goal" :use (ts-gain-the-reached-row-issues-its-own-trained-normalization-coefficient
                       ts-mp-one-complete-row-stores-the-scaled-gain-product-divided-by-its-denominator)
   :in-theory (union-theories '(ts-mp-reference-activation ts-gain-reference-activation ts-mp-scaled-activation ts-mp-gained-value ts-gain-scaled-activation
     ts-factor-data-p commutativity-of-* (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-gain-a-reached-row-enables-its-activation-and-weight-reads
  (let* ((pins (ts-nw-prep parts))
         (p (car pins)) (q (cadr pins)) (r (caddr pins))
         (read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior)))
    (implies (and (ts-nw-layout-p parts) (ts-run-contacts-p pins prior)
                  (ts-nw-aligned-p 0 row pos p prior)
                  (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
             (and (ts-qn-bits-p p) (ts-qn-bits-p q)
                  (equal (svex-eval (ts-gain-row) read) row)
                  (equal (svex-eval (ts-gain-enabled 0) read) 1)
                  (equal (svex-eval (ts-gain-enabled 1) hold) 1)
                  (equal (ts-mp-env-at 2 pins prior)
                         (ts-factor-rising-env q r (ts-row-state-after prior p))))))
  :hints (("Goal" :use (ts-gain-three-clocks-exist-in-a-row
                        (:instance ts-gain-first-two-coordinates (pins (ts-nw-prep parts)))
                        (:instance ts-gain-a-run-supplies-the-first-two-clocks (pins (ts-nw-prep parts)))
                        (:instance ts-gain-index-two-is-the-next-issue-clock (pins (ts-nw-prep parts))))
           :in-theory (union-theories '(ts-gain-eligible-clock-enables-the-checked-ports (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
