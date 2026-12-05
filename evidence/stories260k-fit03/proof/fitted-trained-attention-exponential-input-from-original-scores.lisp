; Derive the exact subtraction result from the selected fitted score and maximum and prove the trained difference is in range.
(in-package "SV")
(include-book "fitted-trained-tape-through-scaled-attention-scores-and-maxima" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-gap-value (head col pos ram tape pins prior)
 (ts-cell-ref-scale (ts-atape-fold 8 head col pos ram tape pins prior)))
(local (fgl::def-fgl-thm ts-gap-max-decode
 (equal (logext 48 (ts-hmax-word old score)) (max (logext 48 old) (logext 40 score))) :rule-classes nil))
(local (defthmd ts-gap-fold-next
 (implies (posp n)
 (equal (logext 48 (ts-gt-max-fold n head pos ram tape pins prior))
  (max (logext 48 (ts-gt-max-fold (1- n) head pos ram tape pins prior)) (ts-gap-value head (1- n) pos ram tape pins prior))))
 :hints (("Goal" :expand ((ts-gt-max-fold n head pos ram tape pins prior))
  :use ((:instance ts-gap-max-decode (old (ts-gt-max-fold (1- n) head pos ram tape pins prior)) (score (ts-scw-scaled (ts-atape-fold 8 head (1- n) pos ram tape pins prior))))
        (:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide (word (ts-atape-fold 8 head (1- n) pos ram tape pins prior))))
  :in-theory (union-theories '(ts-gap-value posp zp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gap-bounded
 (signed-byte-p 31 (ts-gap-value head col pos ram tape pins prior))
 :hints (("Goal" :use ((:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide (word (ts-atape-fold 8 head col pos ram tape pins prior))))
 :in-theory (union-theories '(ts-gap-value) (theory 'minimal-theory))))))
(local (defun ts-gap-count (n) (if (zp n) 0 (1+ (ts-gap-count (1- n))))))
(local (defthmd ts-gap-index
 (implies (and (posp n) (natp col) (< col n))
 (and (natp (1- n)) (or (equal col (1- n)) (< col (1- n)))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(local (defthmd ts-gap-score-below-max
 (implies (and (natp n) (natp col) (< col n))
   (<= (ts-gap-value head col pos ram tape pins prior) (logext 48 (ts-gt-max-fold n head pos ram tape pins prior))))
 :hints (("Goal" :induct (ts-gap-count n) :in-theory (union-theories '((:induction ts-gap-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal col (1- n))) :use (ts-gap-fold-next ts-gap-index)
  :in-theory (union-theories '(max natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :in-theory (enable zp natp)))))
(local (defthmd ts-gap-max-bound
 (implies (posp n) (signed-byte-p 31 (logext 48 (ts-gt-max-fold n head pos ram tape pins prior))))
 :hints (("Goal" :induct (ts-gap-count n) :in-theory (union-theories '((:induction ts-gap-count) posp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal n 1)) :use (ts-gap-fold-next (:instance ts-gap-bounded (col (1- n))))
  :expand ((ts-gt-max-fold 0 head pos ram tape pins prior))
  :in-theory (e/d (max signed-byte-p integer-range-p posp zp) (ts-gt-max-fold ts-gap-value logext)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :in-theory (enable zp posp)))))


(defun ts-gap-original (head col pos ram tape pins prior)
 (- (logext 48 (ts-gt-max-fold (1+ pos) head pos ram tape pins prior)) (ts-gap-value head col pos ram tape pins prior)))
(local (defthmd ts-gap-difference-size
 (implies (and (signed-byte-p 31 a) (signed-byte-p 31 b) (<= b a)) (unsigned-byte-p 31 (- a b)))
 :hints (("Goal" :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p)))))
(local (defthmd ts-gap-plus-one
 (implies (and (natp pos) (natp col) (<= col pos)) (and (posp (1+ pos)) (natp (1+ pos)) (< col (1+ pos))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-gap-each-trained-maximum-minus-causal-score-is-a-nonnegative-31-bit-integer
 (implies (and (natp col) (natp pos) (<= col pos)) (unsigned-byte-p 31 (ts-gap-original head col pos ram tape pins prior)))
 :hints (("Goal" :use (ts-gap-plus-one ts-gap-bounded (:instance ts-gap-max-bound (n (1+ pos))) (:instance ts-gap-score-below-max (n (1+ pos)))
  (:instance ts-gap-difference-size (a (logext 48 (ts-gt-max-fold (1+ pos) head pos ram tape pins prior))) (b (ts-gap-value head col pos ram tape pins prior))))
  :in-theory (union-theories '(ts-gap-original) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-gap-physical (head col st)
 (- (logext 48 (ts-ahead-word :max 48 head st)) (logext 40 (ts-ard-word :score (logapp 7 col head) st))))
(local (fgl::def-fgl-thm ts-gap-row-bits
 (let ((head (loghead 3 h)) (col (loghead 7 j))) (and (unsigned-byte-p 10 (logapp 7 col head))
  (equal (logtail 7 (logapp 7 col head)) head) (equal (loghead 7 (logapp 7 col head)) col))) :rule-classes nil))
(local (defthmd ts-gap-row
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 7 col))
 (and (unsigned-byte-p 10 (logapp 7 col head)) (equal (logtail 7 (logapp 7 col head)) head) (equal (loghead 7 (logapp 7 col head)) col)))
 :hints (("Goal" :use ((:instance ts-gap-row-bits (h head) (j col))) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))
(defthmd ts-gap-the-physical-maximum-minus-score-agrees-with-the-original-tape-at-exponential-entry
 (let ((st (ts-mp-state-at (ts-gt-end pos) pins prior)))
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
  (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos))
  (equal (ts-gap-physical head col st) (ts-gap-original head col pos ram tape pins prior))))
 :hints (("Goal" :use (ts-gap-row
  (:instance ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop (probe (logapp 7 col head)))
  (:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide (word (ts-atape-fold 8 head col pos ram tape pins prior))))
 :in-theory (union-theories '(ts-gap-original ts-gap-physical ts-gap-value) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-gap-the-first-token-supplies-zero-difference-in-every-head
 (implies (and (ts-kwalk-tape-entry-p 0 limit pins prior tape) (ts-nc-live-window-p 111832 pins prior) (unsigned-byte-p 3 head))
 (equal (ts-gap-physical head 0 (ts-mp-state-at 111832 pins prior)) 0))
 :hints (("Goal" :use ((:instance ts-gt-at-the-first-token-the-scaled-score-and-signed-maximum-equal-the-trained-self-dot-product (ram nil)))
  :in-theory (e/d (ts-gap-physical) (ts-mp-state-at ts-cell-ref-scale ts-atape-self-fold ts-ahead-word ts-ard-word logext logapp)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-gap-expr ()
 (s14-public-limit-term 64 (svex-call 'b- (list (svex-call 'signx (list 48 (ts-hraw-q :max nil))) (svex-call 'signx (list 40 (ts-ard-bus :score)))))))
(defun ts-gap-simple (next) (ts-norm-a "simple_value" next))
(defun ts-gap-a (next) (ts-norm-a "a_q" next))
(defun ts-gap-port (age actual)
 (let ((guard (m5d-vg-all (list (ts-factor-cursor 47 age)
      (if (equal age 2) (ts-product-clock-guard-defined '(48 40) (list (ts-hraw-q :max nil) (ts-ard-bus :score)))
       (ts-head-clock-sized 64 (ts-gap-simple nil)))))))
 (ts-qd-selected guard (if actual (if (equal age 7) (ts-gap-a t) (ts-gap-simple t))
    (if (equal age 2) (ts-gap-expr) (ts-gap-simple nil))))))
(ts-factor-compare (ts-gap-port 2 t) (ts-gap-port 2 nil) ts-gap-stage-2)
(ts-factor-compare (ts-gap-port 3 t) (ts-gap-port 3 nil) ts-gap-stage-3)
(ts-factor-compare (ts-gap-port 4 t) (ts-gap-port 4 nil) ts-gap-stage-4)
(ts-factor-compare (ts-gap-port 5 t) (ts-gap-port 5 nil) ts-gap-stage-5)
(ts-factor-compare (ts-gap-port 6 t) (ts-gap-port 6 nil) ts-gap-stage-6)
(ts-factor-compare (ts-gap-port 7 t) (ts-gap-port 7 nil) ts-gap-stage-7)

(local (defthmd ts-gap-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))

(local (defthmd ts-gap-sub
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (svex-call 'b- (list a b)) env) (- (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-minus 4vec-p-when-integerp)))))
(defun ts-gap-word (m s) (loghead 64 (- (logext 48 m) (logext 40 s))))
(defun ts-gap-ready (age env) (if (equal age 2) (ts-hmax-ready 2 env) (unsigned-byte-p 64 (svex-eval (ts-gap-simple nil) env))))
(local (defthmd ts-gap-expr-value
 (implies (ts-gap-ready 2 env) (equal (svex-eval (ts-gap-expr) env) (ts-gap-word (svex-eval (ts-hraw-q :max nil) env) (svex-eval (ts-ard-bus :score) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-gap-expr ts-gap-ready ts-hmax-ready ts-gap-sign ts-gap-sub ts-gap-word ts-rng-width-on-an-integer acl2::unsigned-byte-p-forward (:t logext)  (:e posp) (:e natp) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gap-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-gap-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-gap-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-gap-known-equality m5d-vg-all ts-gap-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-gap-guard (age)
 (m5d-vg-all (list (ts-factor-cursor 47 age)
      (if (equal age 2) (ts-product-clock-guard-defined '(48 40) (list (ts-hraw-q :max nil) (ts-ard-bus :score)))
       (ts-head-clock-sized 64 (ts-gap-simple nil))))))
(local (defthmd ts-gap-guard-on
 (implies (and (natp age) (ts-factor-clock-p 47 age env) (ts-gap-ready age env))
  (equal (svex-eval (ts-gap-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-gap-guard ts-gap-ready ts-hmax-ready ts-gap-cursor-value ts-product-clock-defined-size-makes-the-test-true
    ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p ts-gap-eval-bitand ts-row-eval-of-integer m5d-vg-all
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gap-all-ports
 (implies (member-equal age '(2 3 4 5 6 7)) (equal (svex-eval (ts-gap-port age t) env) (svex-eval (ts-gap-port age nil) env)))
 :hints (("Goal" :use (ts-gap-stage-2 ts-gap-stage-3 ts-gap-stage-4 ts-gap-stage-5 ts-gap-stage-6 ts-gap-stage-7)
    :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-gap-pipeline
 (implies (and (member-equal age '(2 3 4 5 6 7)) (natp age) (ts-factor-clock-p 47 age env) (ts-gap-ready age env))
  (equal (if (equal age 7) (svex-eval (ts-gap-a t) env) (svex-eval (ts-gap-simple t) env))
    (if (equal age 2) (ts-gap-word (svex-eval (ts-hraw-q :max nil) env) (svex-eval (ts-ard-bus :score) env))
        (svex-eval (ts-gap-simple nil) env))))
 :hints (("Goal" :use (ts-gap-guard-on ts-gap-all-ports ts-gap-expr-value
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gap-guard age)) (rhs (if (equal age 7) (ts-gap-a t) (ts-gap-simple t))))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gap-guard age)) (rhs (if (equal age 2) (ts-gap-expr) (ts-gap-simple nil)))))
  :in-theory (union-theories '(ts-gap-port ts-qd-selected ts-gap-guard (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))



(defun ts-eprob-point (pc age head col ell pos limit) (ts-awalk-point pc age head col 0 ell pos limit))
(defun ts-eprob-slot (i head col ell pos limit)
 (if (< i 8) (ts-eprob-point 47 i head col ell pos limit) (ts-eprob-point 48 0 head col ell pos limit)))
(defun ts-esub-entry (head col ell pos limit pins prior)
 (and (ts-cell-coordinates-p head col ell pos limit)
      (ts-resreg-state-p (ts-eprob-point 47 0 head col ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 8 pins prior)))
(defun ts-esub-step-p (i head col ell pos limit)
 (let ((s (ts-eprob-slot i head col ell pos limit)))
 (and (equal (nth 2 s) 47) (equal (nth 3 s) i) (ts-kwalk-clock-p s)
      (equal (ts-body-next-coordinate s) (ts-eprob-slot (1+ i) head col ell pos limit)))))
(local (fgl::def-fgl-thm ts-esub-step-bits
 (let ((i (loghead 3 a)) (head (loghead 3 h)) (col (loghead 7 j))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e)))
   (implies (ts-cell-coordinates-p head col ell pos limit) (ts-esub-step-p i head col ell pos limit))) :rule-classes nil))
(local (defthmd ts-esub-step
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 i))
   (ts-esub-step-p i head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-esub-step-bits (a i) (h head) (j col) (l ell) (p pos) (e limit)))
  :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-esub-count (n) (if (zp n) 0 (1+ (ts-esub-count (1- n))))))
(local (defthmd ts-esub-index
 (implies (and (posp n) (<= n 8)) (and (unsigned-byte-p 3 (1- n)) (natp (1- n)) (equal (1+ (1- n)) n) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-esub-advance
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp n) (<= n 8)
      (ts-resreg-state-p (ts-eprob-point 47 0 head col ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
  (ts-resreg-state-p (ts-eprob-slot n head col ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-esub-count n) :in-theory (union-theories '((:induction ts-esub-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-esub-index (:instance ts-esub-step (i (1- n)))
  (:instance ts-kwalk-each-ordinary-cache-or-attention-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
    (s (ts-eprob-slot (1- n) head col ell pos limit)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
  :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
  :in-theory (union-theories '(ts-esub-step-p ts-mp-env-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(natp zp ts-eprob-slot (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score
 (implies (ts-esub-entry head col ell pos limit pins prior)
  (ts-resreg-state-p (ts-eprob-point 48 0 head col ell pos limit) (nth 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use ((:instance ts-esub-advance (n 8))) :in-theory (union-theories '(ts-esub-entry ts-eprob-slot (:e natp) (:e <)) (theory 'minimal-theory)))))
(local (defthmd ts-esub-at
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (and (ts-resreg-state-p (ts-eprob-point 47 i head col ell pos limit) (nth i pins) (ts-mp-state-at i pins prior))
       (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :use ((:instance ts-esub-advance (n i)) (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8)))
  :in-theory (union-theories '(ts-esub-entry ts-eprob-slot (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-esub-fields-sized
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (natp i) (< i 8))
   (and (unsigned-byte-p 7 i) (unsigned-byte-p 10 head)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-esub-decode
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-resreg-state-p (ts-eprob-point 47 i head col ell pos limit) pin prior)
       (ts-cell-coordinates-p head col ell pos limit) (natp i) (< i 8) (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 47 i env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
       (implies (bitp i) (ts-ard-clock-p :score 47 i head col 0 env)))))
 :hints (("Goal" :use ts-esub-fields-sized :in-theory (union-theories '(ts-cell-coordinates-p ts-resreg-state-p ts-eprob-point ts-awalk-point ts-body-state ts-factor-clock-p ts-qa-clock-p
        ts-gain-row ts-ard-clock-p ts-ard-coordinates-p acl2::cons-equal car-cons cdr-cons
        member-equal (:e unsigned-byte-p) (:e ts-ard-pcs) (:e ts-ard-grid-p) (:e ts-ard-component-p)
        (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (natp i) (< i 8))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p 47 i env) (ts-qa-clock-p env)
       (equal (svex-eval (ts-gain-row) env) head) (implies (bitp i) (ts-ard-clock-p :score 47 i head col 0 env)))))
 :hints (("Goal" :use (ts-esub-at (:instance ts-esub-decode (pin (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-esub-entry ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-esub-next-arithmetic
 (implies (natp i) (and (posp (+ 1 i)) (integerp (+ 1 i)) (equal (+ -1 (+ 1 i)) i)))))
(local (defthmd ts-esub-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior)
   (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
  :in-theory (union-theories '(zp natp ts-esub-next-arithmetic) (theory 'minimal-theory))))))
(local (defthmd ts-esub-word-follows
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
   (and (equal (svex-eval (ts-gap-simple nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-gap-simple t) (ts-mp-env-at i pins prior)))
        (equal (svex-eval (ts-gap-a nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-gap-a t) (ts-mp-env-at i pins prior)))))
 :hints (("Goal" :use (
   (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path '("core" . "simple_value"))
    (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior)))
   (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path '("core" . "a_q"))
    (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
 :in-theory (union-theories '(ts-esub-next-state ts-gap-simple ts-gap-a ts-norm-a ts-mp-env-at ts-factor-rising-env
    (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-esub-base
 (and (equal (ts-mp-state-at 0 pins prior) prior) (equal (ts-mp-state-at 1 pins prior) (ts-row-state-after prior (nth 0 pins))))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior))
   :in-theory (union-theories '((:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-esub-read-windows
 (implies (ts-esub-entry head col ell pos limit pins prior)
      (and (ts-hraw-read-p 47 head (nth 0 pins) (nth 1 pins) prior) (ts-ard-read-p :score 47 head col 0 (nth 0 pins) (nth 1 pins) prior)))
 :hints (("Goal" :use ((:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts (i 0))
   (:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts (i 1)) )
   :in-theory (union-theories '(ts-hraw-read-p ts-hraw-clock-p ts-ard-read-p ts-mp-env-at ts-factor-rising-env ts-esub-base
         ts-esub-entry ts-cell-coordinates-p (:e member-equal) (:e bitp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-esub-original (head col prior)
 (ts-gap-word (ts-ahead-word :max 48 head prior) (ts-ard-word :score (logapp 7 col head) prior)))
(local (defthmd ts-esub-at-issue
 (let ((env (ts-mp-env-at 2 pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (and (ts-gap-ready 2 env) (equal (ts-gap-word (svex-eval (ts-hraw-q :max nil) env) (svex-eval (ts-ard-bus :score) env))
         (ts-esub-original head col prior)))))
 :hints (("Goal" :use (ts-esub-read-windows
    (:instance ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head (pc 47) (row head)
       (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)))
    (:instance ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word (pc 47) (site :score) (inner 0)
       (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins))))
   :expand ((ts-mp-state-at 2 pins prior))
   :in-theory (union-theories '(ts-gap-ready ts-hmax-ready ts-esub-original ts-hmax-inputs ts-hraw-index ts-ard-index ts-factor-rising-env ts-mp-env-at ts-esub-base
     (:e ts-hraw-bank) (:e ts-ard-grid-p) (:e ts-ard-bank) (:e ts-ahead-width) (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-esub-width (unsigned-byte-p 64 (ts-esub-original head col prior))
 :hints (("Goal" :in-theory (enable ts-esub-original ts-gap-word bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-esub-through
 (let ((v (ts-esub-original head col prior)) (env (ts-mp-env-at i pins prior)))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (member-equal i '(2 3 4 5 6))
       (or (equal i 2) (equal (svex-eval (ts-gap-simple nil) env) v)))
  (equal (svex-eval (ts-gap-simple nil) (ts-mp-env-at (1+ i) pins prior)) v)))
 :hints (("Goal" :use (ts-esub-at-issue ts-esub-width (:instance ts-gap-pipeline (age i) (env (ts-mp-env-at i pins prior)))
   ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts
   ts-esub-word-follows)
   :in-theory (union-theories '(ts-gap-ready member-equal  (:e member-equal) (:e car) (:e cdr) (:e consp) (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (equal (svex-eval (ts-gap-a nil) (ts-mp-env-at 8 pins prior)) (ts-esub-original head col prior)))
 :hints (("Goal" :use (ts-esub-width (:instance ts-esub-through (i 2)) (:instance ts-esub-through (i 3)) (:instance ts-esub-through (i 4)) (:instance ts-esub-through (i 5)) (:instance ts-esub-through (i 6))
   (:instance ts-esub-the-single-live-entry-determines-the-subtraction-clocks-and-original-memory-contacts (i 7))
   (:instance ts-gap-pipeline (age 7) (env (ts-mp-env-at 7 pins prior))) (:instance ts-esub-word-follows (i 7)))
   :in-theory (union-theories '(ts-gap-ready  (:e binary-+) (:e natp) (:e <) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
