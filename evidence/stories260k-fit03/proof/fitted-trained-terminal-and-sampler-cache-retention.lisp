; Preserve each fitted cache word through final normalization, scoring, and sampling.
(in-package "SV")
(include-book "fitted-trained-passive-arithmetic-readiness" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm ts-kfinal-the-fixed-program-cannot-return-to-cache-copy-after-the-final-layer
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i))
        (j (loghead 8 j)) (k (loghead 3 k)) (ell (loghead 3 ell))
        (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit))
        (next (cadr (s14-progress-row s *m5d-vg-healthy-status*))))
 (implies (and (<= 90 pc) (< pc 99) (equal pos limit) (s14-progress-domain s))
    (and (<= 90 (nth 2 next)) (<= (nth 2 next) 99)
         (equal (nth 8 next) pos) (equal (nth 9 next) limit))))
 :rule-classes nil)

(defthmd ts-kfinal-a-terminal-program-step-keeps-the-position-and-stays-away-from-cache-copy
 (implies (and (ts-body-canonical-active-p s) (<= 90 (nth 2 s)) (< (nth 2 s) 99)
               (equal (nth 8 s) (nth 9 s)))
  (and (<= 90 (nth 2 (ts-body-next-coordinate s)))
       (<= (nth 2 (ts-body-next-coordinate s)) 99)
       (equal (nth 8 (ts-body-next-coordinate s)) (nth 8 s))
       (equal (nth 9 (ts-body-next-coordinate s)) (nth 9 s))))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget
       (:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance ts-kfinal-the-fixed-program-cannot-return-to-cache-copy-after-the-final-layer
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
   :expand ((ts-body-canonical-active-p s))
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kfinal-read-program-counter-from-the-coordinate
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
     (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-kfinal-a-qualified-edge-without-a-copy-instruction-retains-the-cache
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
 (implies (and (ts-qn-bits-p p) (ts-kpage-away-p v pc) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-row-state-after prior p))
          (ts-kbus-original v head col inner ell prior))))
 :hints (("Goal" :use ((:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
       (n 1) (pins (list p))))
  :expand ((ts-kpage-span-p v 1 (list p) prior)
           (ts-mp-state-at 1 (list p) prior) (ts-mp-state-at 0 (list p) prior)
           (ts-kpage-span-p v 0 (list p) prior))
  :in-theory (union-theories '(ts-mp-env-at nth car-cons cdr-cons
       (:e nth) (:e zp) (:e binary-+) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-the-next-terminal-clock-is-legal-and-cannot-touch-the-cache
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (<= 90 (nth 2 s)) (equal (nth 8 s) (nth 9 s))
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
    (and (ts-qn-bits-p (car pins))
         (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) (ts-qn-env (car pins) prior)))
         (<= 90 (nth 2 (ts-body-next-coordinate s)))
         (equal (nth 8 (ts-body-next-coordinate s)) (nth 9 (ts-body-next-coordinate s)))))
 :hints (("Goal" :use (
   ts-kfinal-a-terminal-program-step-keeps-the-position-and-stays-away-from-cache-copy
   (:instance ts-kfinal-read-program-counter-from-the-coordinate (env (ts-qn-env (car pins) prior)))
   (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env (car pins) prior))))
  :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
  :in-theory (union-theories '(ts-body-current ts-qn-env ts-qn-bits-p ts-kpage-away-p
      ts-engine-active-p ts-product-clock-defined-operands-p ts-body-cursor-forms ts-body-cursor-order
      (:e natp) (:e <) (:e equal) (:e consp) (:e car) (:e cdr) (:e endp) endp car-cons cdr-cons)
       (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kfinal-final-normalization-and-head-clearing-retain-the-cache
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s) (<= 90 (nth 2 s))
               (equal (nth 8 s) (nth 9 s)) (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-row-replay pins prior))
          (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
   :in-theory (union-theories '((:induction ts-run-induct) ts-row-replay ts-run-before-head-p ts-run-contacts-p endp)
       (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement
      ts-kfinal-the-next-terminal-clock-is-legal-and-cannot-touch-the-cache
      (:instance ts-kfinal-a-qualified-edge-without-a-copy-instruction-retains-the-cache (p (car pins))))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-kfinal-the-guarded-vocabulary-pc (actual)
 (svex-call '?* (list (svex-call '=== (list (ts-head-clock-control-word) 355))
    (if actual (ts-launch-observe :pc) 99) 0)))
(ts-factor-compare (ts-kfinal-the-guarded-vocabulary-pc t) (ts-kfinal-the-guarded-vocabulary-pc nil)
                   ts-kfinal-the-fitted-vocabulary-opcode-is-the-scoring-counter)
(local (defthmd ts-kfinal-the-vocabulary-clock-is-away-from-cache-copy
 (implies (ts-head-clock-live-mac-p env)
   (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) env)))
 :hints (("Goal" :use (ts-kfinal-the-fitted-vocabulary-opcode-is-the-scoring-counter)
   :in-theory (union-theories '(ts-kfinal-the-guarded-vocabulary-pc ts-head-clock-live-mac-p
     ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux ts-row-eval-of-integer
     ts-kpage-away-p member-equal car-cons cdr-cons (:e consp) (:e integerp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kfinal-one-qualified-scoring-clock-holds-every-cache-word
 (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
 (implies (and (natp n) (< n 262144) (< n (len pins)) (ts-head-clock-live-mac-p first)
      (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state (1+ n) pins prior))
          (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior)))))
 :hints (("Goal" :use (
    ts-head-maximum-indexed-head-clock-is-live ts-head-logit-slot-state-is-advanced-by-one-sample
    (:instance ts-kfinal-the-vocabulary-clock-is-away-from-cache-copy (env (ts-head-arithmetic-slot-env n pins prior)))
    (:instance ts-kfinal-a-qualified-edge-without-a-copy-instruction-retains-the-cache
            (p (nth n pins)) (prior (ts-head-arithmetic-slot-state n pins prior))))
   :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-qn-env ts-qn-bits-p (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-kfinal-count (n) (if (zp n) 0 (+ 1 (ts-kfinal-count (1- n))))))
(defthmd ts-kfinal-all-vocabulary-scoring-clocks-retain-every-cache-word
 (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
 (implies (and (natp n) (<= n 262144) (<= n (len pins)) (ts-head-clock-live-mac-p first)
      (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior))))
 :hints (("Goal" :induct (ts-kfinal-count n)
    :in-theory (union-theories '((:induction ts-kfinal-count) posp zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-kfinal-one-qualified-scoring-clock-holds-every-cache-word (n (1- n))))
     :in-theory (union-theories '(natp zp posp acl2::associativity-of-+ acl2::commutativity-of-+
           acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-head-logit-zero-clock-slot-state (:e zp))
          (theory 'minimal-theory)))))

(defun-sk ts-kfinal-passive-sampler-prefix-p (n pins prior)
 (forall k
  (implies (and (natp k) (< k n))
   (equal (svex-eval (ts-control-core-busy-form) (ts-head-arithmetic-slot-env k pins prior)) 0)))
 :rewrite :direct)

(local (defthmd ts-kfinal-a-passive-slot-holds-every-cache-word
 (implies (and (natp k) (< k (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
               (equal (svex-eval (ts-control-core-busy-form) (ts-head-arithmetic-slot-env k pins prior)) 0)
               (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state (1+ k) pins prior))
          (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state k pins prior))))
 :hints (("Goal" :use (
     (:instance ts-mass-scan-indexed-edge-has-live-pins (n k))
     (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n k))
     (:instance ts-kpass-a-passive-fitted-edge-preserves-every-cache-word
          (pin (nth k pins)) (prior (ts-head-arithmetic-slot-state k pins prior))))
   :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-qn-bits-p ts-kpass-edge-p ts-qn-env (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-dropping-the-last-slot-keeps-the-passive-prefix-condition
 (implies (and (posp n) (ts-kfinal-passive-sampler-prefix-p n pins prior))
   (ts-kfinal-passive-sampler-prefix-p (1- n) pins prior))
 :hints (("Goal" :use ((:instance ts-kfinal-passive-sampler-prefix-p-necc
       (k (ts-kfinal-passive-sampler-prefix-p-witness (1- n) pins prior))))
  :expand ((ts-kfinal-passive-sampler-prefix-p (1- n) pins prior))
  :in-theory (union-theories '(posp natp (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kfinal-a-passive-sampler-prefix-retains-every-cache-word
 (implies (and (natp n) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
          (ts-kfinal-passive-sampler-prefix-p n pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :induct (ts-kfinal-count n)
    :in-theory (union-theories '((:induction ts-kfinal-count) posp zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (
     ts-kfinal-dropping-the-last-slot-keeps-the-passive-prefix-condition
     (:instance ts-kfinal-a-passive-slot-holds-every-cache-word (k (1- n)))
     (:instance ts-kfinal-passive-sampler-prefix-p-necc (k (1- n))))
     :in-theory (union-theories '(natp zp posp acl2::associativity-of-+ acl2::commutativity-of-+
           acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-head-logit-zero-clock-slot-state (:e zp))
          (theory 'minimal-theory)))))

(defthmd ts-kfinal-all-mass-scan-clocks-retain-every-cache-word
 (implies (and (natp n) (<= n 2048) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (ts-kfinal-a-passive-sampler-prefix-retains-every-cache-word
       (:instance ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
            (n (ts-kfinal-passive-sampler-prefix-p-witness n pins prior))))
   :expand ((ts-kfinal-passive-sampler-prefix-p n pins prior))
   :in-theory (union-theories '(ts-mass-scan-contacts-at natp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kfinal-all-cdf-read-and-crossing-clocks-retain-every-cache-word
 (implies (and (natp n) (<= n 1024) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state n pins prior))
          (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (ts-kfinal-a-passive-sampler-prefix-retains-every-cache-word
       (:instance ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target
            (n (ts-kfinal-passive-sampler-prefix-p-witness n pins prior))))
   :expand ((ts-kfinal-passive-sampler-prefix-p n pins prior))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at natp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kfinal-the-two-draw-clocks-retain-every-cache-word
 (let* ((env (ts-row-edge-env rst rx prior))
        (second (ts-row-state-after prior (list rst rx)))
        (out (ts-row-state-after second (list rotate-rst rotate-rx))))
 (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx) (booleanp v)
        (ts-control-live-phase-p 5 t env)
        (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) env))
        (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) env)))
  (equal (ts-kbus-original v head col inner ell out) (ts-kbus-original v head col inner ell prior))))
 :hints (("Goal" :use (
   (:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
          (next-rst rotate-rst) (next-rx rotate-rx))
   (:instance ts-kpass-a-passive-fitted-edge-preserves-every-cache-word (pin (list rst rx)))
   (:instance ts-kpass-a-passive-fitted-edge-preserves-every-cache-word
        (pin (list rotate-rst rotate-rx)) (prior (ts-row-state-after prior (list rst rx)))))
  :in-theory (union-theories '(ts-control-live-phase-p ts-qn-env ts-qn-bits-p ts-kpass-edge-p
       car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kfinal-all-scaled-draw-product-clocks-retain-every-cache-word
 (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
 (implies (and (equal (+ k (len history)) 64) (ts-product-clock-ready-p k total word work first)
               (ts-head-clock-uncanceled-window-p history prior pos) (booleanp v))
    (equal (ts-kbus-original v head col inner ell (ts-row-replay history prior))
           (ts-kbus-original v head col inner ell prior))))
 :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
     :in-theory (union-theories '((:induction ts-product-clock-run-induction)
           endp len car-cons cdr-cons (:e consp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
     :do-not '(preprocess generalize eliminate-destructors))
   ("Subgoal *1/2" :cases ((consp (cdr history)))
    :use (ts-product-clock-live-window-supplies-pins-and-next-cancellation
         ts-product-clock-next-index-and-shift-remain-in-range
         (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
         (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                     (rst (caar history)) (rx (cadar history)) (next-rst (caadr history)) (next-rx (cadadr history)))
         (:instance ts-kpass-a-passive-fitted-edge-preserves-every-cache-word (pin (car history))))
    :expand ((ts-row-replay history prior) (ts-row-replay (cdr history) (ts-row-state-after prior (car history))))
    :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p ts-qn-env ts-qn-bits-p ts-kpass-edge-p
        ts-product-clock-logtail-one-is-floor-half unsigned-byte-p integer-range-p posp natp zp endp len
        acl2::nfix-when-natp (:type-prescription len) acl2::fold-consts-in-+ commutativity-of-+
        associativity-of-+ fix-of-number unicity-of-0 car-cons cdr-cons
        (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal) (:e <) (:e binary-+) (:e expt))
        (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors))
  ("Subgoal *1/1" :expand ((ts-row-replay history prior))
     :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory)))))
