; Carry the trained exponential on the real clock through the attention write-data bus and SwiGLU scalar register.
(in-package "SV")
(include-book "fitted-trained-exponential-rom" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-fa-simple (next) (ts-norm-a "simple_value" next))
(defun ts-fa-exp32 (next) (ts-launch-word 32 '("core" . "e_q") next))
(defun ts-fa-edge-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age)
   (if (equal age 2)
     (m5d-vg-all (list (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" nil))
       (ts-head-clock-sized 31 (ts-fe-result nil)) (ts-exp-in-range (ts-fe-result nil)))) (if (equal age 7) (ts-head-clock-sized 64 (ts-fa-simple nil)) 1)))))
(defun ts-fa-tested (pc age actual)
 (ts-qd-selected (ts-fa-edge-guard pc age)
   (cond ((equal age 2) (if actual (ts-fa-simple t) (ts-fe-result nil)))
         ((and (equal pc 76) (equal age 7)) (if actual (ts-fa-exp32 t) (s14-public-limit-term 32 (ts-fa-simple nil))))
         (t (if actual (ts-fa-simple t) (ts-fa-simple nil))))))
(ts-factor-compare (ts-fa-tested 48 2 t) (ts-fa-tested 48 2 nil) ts-fa-48-checked-2)
(ts-factor-compare (ts-fa-tested 48 3 t) (ts-fa-tested 48 3 nil) ts-fa-48-checked-3)
(ts-factor-compare (ts-fa-tested 48 4 t) (ts-fa-tested 48 4 nil) ts-fa-48-checked-4)
(ts-factor-compare (ts-fa-tested 48 5 t) (ts-fa-tested 48 5 nil) ts-fa-48-checked-5)
(ts-factor-compare (ts-fa-tested 48 6 t) (ts-fa-tested 48 6 nil) ts-fa-48-checked-6)
(ts-factor-compare (ts-fa-tested 76 2 t) (ts-fa-tested 76 2 nil) ts-fa-76-checked-2)
(ts-factor-compare (ts-fa-tested 76 3 t) (ts-fa-tested 76 3 nil) ts-fa-76-checked-3)
(ts-factor-compare (ts-fa-tested 76 4 t) (ts-fa-tested 76 4 nil) ts-fa-76-checked-4)
(ts-factor-compare (ts-fa-tested 76 5 t) (ts-fa-tested 76 5 nil) ts-fa-76-checked-5)
(ts-factor-compare (ts-fa-tested 76 6 t) (ts-fa-tested 76 6 nil) ts-fa-76-checked-6)
(ts-factor-compare (ts-fa-tested 76 7 t) (ts-fa-tested 76 7 nil) ts-fa-76-checked-7)

(defun ts-fa-prob-store (actual)
 (ts-qd-selected (ts-fa-edge-guard 48 7)
   (if actual (ts-head-score-word-form "head_score" 40) (s14-public-limit-term 40 (ts-fa-simple nil)))))
(ts-factor-compare (ts-fa-prob-store t) (ts-fa-prob-store nil) ts-fa-48-probability-write-data)

(local (defthmd ts-fa-mux-evaluation
 (equal (svex-eval (ts-slow-select c a b) env) (4vec-? (svex-eval c env) (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable ts-slow-select svex-eval svexlist-eval svex-apply)))))
(local (defthmd ts-fa-both-edges-see-the-same-rom-output
 (implies (ts-qn-bits-p p)
   (and (equal (svex-eval (ts-exp-field "endpoint_select_q" nil) (ts-factor-rising-env p q prior))
               (svex-eval (ts-exp-field "endpoint_select_q" t) (ts-qn-env p prior)))
        (equal (svex-eval (ts-engine-lut-high-word 0) (ts-factor-rising-env p q prior))
               (svex-eval (ts-exp-next-payload 0) (ts-qn-env p prior)))))
 :hints (("Goal" :expand ((ts-engine-lut-high-word 0) (ts-exp-next-payload 0)
           (ts-engine-lut-high-word 1) (ts-exp-next-payload 1)
           (ts-engine-lut-high-word 2) (ts-exp-next-payload 2)
           (ts-engine-lut-high-word 3) (ts-exp-next-payload 3)
           (ts-engine-lut-high-word 4) (ts-exp-next-payload 4)
           (ts-engine-lut-high-word 5) (ts-exp-next-payload 5)
           (ts-engine-lut-high-word 6) (ts-exp-next-payload 6)
           (ts-engine-lut-high-word 7) (ts-exp-next-payload 7))
     :in-theory (union-theories '(ts-exp-field ts-engine-lut-bank ts-rad-a-physical-state-word-follows-one-clock
         ts-row-eval-constant-width-concat (:e ts-head-weight-path-compatible-p) (:e natp) (:e <) (:e not) (:e equal)
         (:e str::natstr) (:e string-append-lst) (:e string-append) (:e binary-append) (:e zp) (:e binary-+)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fa-the-next-arithmetic-clock-sees-the-exponential-of-the-original-operand
 (let* ((issue (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior))
        (i (s14-exp-index-of (svex-eval (ts-fe-operand) issue))) (result (svex-eval (ts-fe-result nil) after)))
  (implies (and (ts-qn-bits-p p) (ts-fe-request-p pc issue))
    (and (equal result (nth i (exp-words))) (unsigned-byte-p 31 result) (posp result) (<= result 1073741824)
         (bitp (svex-eval (ts-exp-field "endpoint_select_q" nil) after)))))
 :hints (("Goal" :use (ts-fa-both-edges-see-the-same-rom-output
    (:instance ts-fe-both-core-lookups-select-the-exact-trained-table-word (env (ts-qn-env p prior)))
    (:instance ts-fe-attention-and-swiglu-issue-at-the-clamped-index (env (ts-qn-env p prior)))
    (:instance s14-exp-index-bounds (a (svex-eval (ts-fe-operand) (ts-qn-env p prior))))
    (:instance s14-exp-legal-model-word (i (s14-exp-index-of (svex-eval (ts-fe-operand) (ts-qn-env p prior))))))
  :in-theory (union-theories '(ts-fe-result ts-fe-request-p ts-fa-mux-evaluation ts-row-eval-of-integer (:e bitp) (:e integerp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fa-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fa-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fa-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-fa-known-equality m5d-vg-all ts-fa-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))



(local (defthmd ts-fa-range-on-a-number
 (implies (and (unsigned-byte-p 31 (svex-eval x env)) (posp (svex-eval x env)) (<= (svex-eval x env) 1073741824))
   (equal (svex-eval (ts-exp-in-range x) env) 1))
 :hints (("Goal" :in-theory (enable ts-exp-in-range m5d-vg-all m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
       4vec-bitand 4vec-< 2vec-p bool->vec 4vec-concat 4vec-fix 4vec-p)))))
(defun ts-fa-active-p (pc age env)
 (and (member-equal pc '(48 76)) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env)
    (cond ((equal age 2) (let ((v (svex-eval (ts-fe-result nil) env))) (and (bitp (svex-eval (ts-exp-field "endpoint_select_q" nil) env))
                      (unsigned-byte-p 31 v) (posp v) (<= v 1073741824))))
          ((equal age 7) (unsigned-byte-p 64 (svex-eval (ts-fa-simple nil) env))) (t t))))
(local (defthmd ts-fa-number-bit-has-one-bit (implies (bitp v) (unsigned-byte-p 1 v)) :hints (("Goal" :in-theory (enable bitp)))))
(local (defthmd ts-fa-good-edge
 (implies (ts-fa-active-p pc age env) (equal (svex-eval (ts-fa-edge-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fa-active-p ts-fa-edge-guard ts-fa-range-on-a-number ts-fa-cursor-value
    ts-fa-number-bit-has-one-bit ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-fa-eval-bitand ts-row-eval-of-integer
    member-equal endp car-cons cdr-cons (:e equal) (:e consp) (:e integerp) (:e natp) (:e 4vec-bitand) (:e car) (:e cdr) (:e endp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fa-data (pc age actual)
 (cond ((equal age 2) (if actual (ts-fa-simple t) (ts-fe-result nil)))
       ((equal age 7) (if (equal pc 76) (if actual (ts-fa-exp32 t) (s14-public-limit-term 32 (ts-fa-simple nil)))
                                   (if actual (ts-head-score-word-form "head_score" 40) (s14-public-limit-term 40 (ts-fa-simple nil)))))
       (t (if actual (ts-fa-simple t) (ts-fa-simple nil)))))
(local (defthmd ts-fa-port-checks
 (implies (and (member-equal pc '(48 76)) (member-equal age '(2 3 4 5 6 7)))
   (equal (svex-eval (ts-qd-selected (ts-fa-edge-guard pc age) (ts-fa-data pc age t)) env)
          (svex-eval (ts-qd-selected (ts-fa-edge-guard pc age) (ts-fa-data pc age nil)) env)))
 :hints (("Goal" :use (ts-fa-48-probability-write-data ts-fa-48-checked-2 ts-fa-48-checked-3 ts-fa-48-checked-4 ts-fa-48-checked-5 ts-fa-48-checked-6 ts-fa-76-checked-2 ts-fa-76-checked-3 ts-fa-76-checked-4 ts-fa-76-checked-5 ts-fa-76-checked-6 ts-fa-76-checked-7)
   :in-theory (union-theories '(ts-fa-tested ts-fa-prob-store ts-fa-data member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fa-the-exponential-enters-the-arithmetic-register-and-reaches-the-write-data
 (implies (ts-fa-active-p pc age env) (equal (svex-eval (ts-fa-data pc age t) env) (svex-eval (ts-fa-data pc age nil) env)))
 :hints (("Goal" :use (ts-fa-good-edge ts-fa-port-checks
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-fa-edge-guard pc age)) (rhs (ts-fa-data pc age t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-fa-edge-guard pc age)) (rhs (ts-fa-data pc age nil))))
  :in-theory (union-theories '(ts-fa-active-p ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fa-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-fa-adjacent
 (implies (natp i)
   (equal (ts-mp-env-at (1+ i) pins prior) (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-fa-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fa-simple-follows-the-physical-clock
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
  (equal (svex-eval (ts-fa-simple nil) (ts-mp-env-at (1+ i) pins prior))
         (svex-eval (ts-fa-simple t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-fa-adjacent (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path '("core" . "simple_value"))
     (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-fa-simple ts-norm-a ts-mp-env-at (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fa-model-word-fits-on-the-bus
 (implies (unsigned-byte-p 31 (svex-eval x env))
   (and (unsigned-byte-p 64 (svex-eval x env)) (equal (svex-eval (s14-public-limit-term 32 x) env) (svex-eval x env))
          (equal (svex-eval (s14-public-limit-term 40 x) env) (svex-eval x env))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p s14-public-limit-term svex-eval svexlist-eval svex-apply
      4vec-concat 2vec-p 2vec->val)))))
(defun ts-fa-word (pins prior) (nth (s14-exp-index-of (svex-eval (ts-fe-operand) (ts-mp-env-at 0 pins prior))) (exp-words)))
(local (defthmd ts-fa-issue-fills-the-first-arithmetic-stage
 (implies (and (ts-fe-request-p pc (ts-mp-env-at 0 pins prior)) (ts-qn-bits-p (nth 0 pins)) (ts-qn-bits-p (nth 1 pins))
       (ts-factor-clock-p pc 2 (ts-mp-env-at 1 pins prior)))
     (and (unsigned-byte-p 31 (ts-fa-word pins prior))
          (equal (svex-eval (ts-fa-simple nil) (ts-mp-env-at 2 pins prior)) (ts-fa-word pins prior))))
 :hints (("Goal" :use ((:instance ts-fa-the-next-arithmetic-clock-sees-the-exponential-of-the-original-operand
          (p (nth 0 pins)) (q (nth 1 pins)) (prior (ts-mp-state-at 0 pins prior)))
      (:instance ts-fa-adjacent (i 0)) (:instance ts-fa-simple-follows-the-physical-clock (i 1))
      (:instance ts-fa-the-exponential-enters-the-arithmetic-register-and-reaches-the-write-data (age 2) (env (ts-mp-env-at 1 pins prior))))
    :in-theory (union-theories '(ts-fa-word ts-mp-env-at ts-fa-data ts-fe-request-p ts-fa-active-p (:e natp) (:e binary-+) (:e member-equal) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fa-arithmetic-value-holds-to-retirement
 (implies (and (member-equal pc '(48 76)) (member-equal i '(2 3 4 5)) (ts-factor-clock-p pc (1+ i) (ts-mp-env-at i pins prior))
         (ts-qn-bits-p (nth i pins)))
     (equal (svex-eval (ts-fa-simple nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-fa-simple nil) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-fa-simple-follows-the-physical-clock
      (:instance ts-fa-the-exponential-enters-the-arithmetic-register-and-reaches-the-write-data (age (1+ i)) (env (ts-mp-env-at i pins prior))))
    :in-theory (union-theories '(ts-fa-active-p ts-fa-data member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e natp) (:e binary-+))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fa-aligned-p (n pc pins prior)
 (if (zp n) (ts-fe-request-p pc (ts-mp-env-at 0 pins prior))
   (and (ts-qn-bits-p (nth (1- n) pins)) (ts-factor-clock-p pc (1+ n) (ts-mp-env-at n pins prior)) (ts-fa-aligned-p (1- n) pc pins prior))))
(defthmd ts-fa-attention-and-swiglu-retire-the-exponential-of-the-original-signed-operand
 (let* ((env (ts-mp-env-at 6 pins prior)) (word (ts-fa-word pins prior)))
  (implies (ts-fa-aligned-p 6 pc pins prior)
    (and (unsigned-byte-p 31 word)
     (equal (svex-eval (if (equal pc 76) (ts-fa-exp32 t) (ts-head-score-word-form "head_score" 40)) env) word))))
 :hints (("Goal" :use (ts-fa-issue-fills-the-first-arithmetic-stage
       (:instance ts-fa-arithmetic-value-holds-to-retirement (i 2))
       (:instance ts-fa-arithmetic-value-holds-to-retirement (i 3))
       (:instance ts-fa-arithmetic-value-holds-to-retirement (i 4))
       (:instance ts-fa-arithmetic-value-holds-to-retirement (i 5))
       (:instance ts-fa-the-exponential-enters-the-arithmetic-register-and-reaches-the-write-data (age 7) (env (ts-mp-env-at 6 pins prior)))
       (:instance ts-fa-model-word-fits-on-the-bus (x (ts-fa-simple nil)) (env (ts-mp-env-at 6 pins prior))))
    :expand ((ts-fa-aligned-p 0 pc pins prior) (ts-fa-aligned-p 1 pc pins prior) (ts-fa-aligned-p 2 pc pins prior) (ts-fa-aligned-p 3 pc pins prior) (ts-fa-aligned-p 4 pc pins prior) (ts-fa-aligned-p 5 pc pins prior) (ts-fa-aligned-p 6 pc pins prior))
    :cases ((equal pc 76))
    :in-theory (union-theories '(ts-fa-aligned-p ts-fa-data ts-fa-active-p ts-fe-request-p (:e binary-+) (:e zp) (:e member-equal) (:e equal))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
