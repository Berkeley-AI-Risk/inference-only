; The mapped tape retains every token on each qualified live clock before scoring.
(in-package "SV")
(include-book "fitted-trained-multiple-positions-to-sampled-result" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-lpos-layer-clock-is-natural-and-covers-its-prefix
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lfront-layer-clock pos)) (natp (ts-lfront-output-clock pos))
       (<= 94352 (ts-lfront-layer-clock pos)) (<= 108944 (ts-lfront-layer-clock pos))
       (<= 109456 (ts-lfront-layer-clock pos)) (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :in-theory (enable ts-lfront-layer-clock ts-lfront-output-clock ts-latt-clock-span
        ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
        natp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-tape-domain
 (implies (ts-lpos-tape-p pos limit pins prior ram tape)
  (and (unsigned-byte-p 7 pos) (natp pos) (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-tape-p ts-ed-entry-p natp acl2::unsigned-byte-p-forward)
     (theory 'minimal-theory))))))

(local (defthmd ts-lpos-clock-arithmetic
 (implies (unsigned-byte-p 7 pos)
  (let* ((clock (ts-lfront-layer-clock pos)) (normalizer (ts-lpos-fifth-normalizer-clock pos))
         (end (ts-lpos-end-clock pos)) (proj (ts-lpos-fifth-projection-clock pos)))
   (and (natp normalizer) (natp end) (natp proj) (natp (* 4 clock))
        (<= normalizer end) (<= proj end) (<= (ts-lfront-output-clock pos) clock))))
 :hints (("Goal" :use (ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
   :in-theory (e/d (ts-lpos-fifth-normalizer-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock natp)
                   (ts-lfront-layer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lpos-position-index-in-range
 (implies (and (natp pos) (posp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (and (unsigned-byte-p 7 pos) (natp (1+ pos)) (unsigned-byte-p 7 (1+ pos)) (< pos limit)
       (natp (1- n)) (equal (+ (1+ pos) (1- n)) (+ pos n))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-prefix-clock-is-natural
 (implies (and (natp pos) (natp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (union-theories '((:induction ts-lpos-prefix-clock) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lpos-position-index-in-range ts-lpos-clock-arithmetic)
    :expand ((ts-lpos-prefix-clock pos n))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-lpos-prefix-clock pos 0))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-lpos-position-prefix-clock-cuts
 (let* ((k (ts-lpos-end-clock pos)) (rest (ts-lpos-prefix-clock (1+ pos) (1- n))))
  (implies (and (natp pos) (posp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
   (and (natp k) (natp rest) (natp (+ k 520)) (natp (+ rest 520))
        (natp (+ (ts-lpos-prefix-clock pos n) 520))
        (equal (+ k rest) (ts-lpos-prefix-clock pos n))
        (equal (+ k (+ rest 520)) (+ (ts-lpos-prefix-clock pos n) 520))
        (<= (+ k 520) (+ (ts-lpos-prefix-clock pos n) 520)))))
 :hints (("Goal" :use (ts-lpos-position-index-in-range ts-lpos-clock-arithmetic
      (:instance ts-lpos-prefix-clock-is-natural (pos (1+ pos)) (n (1- n))))
    :expand ((ts-lpos-prefix-clock pos n))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-lpos-tape-write-contact () (ts-row-pre-contact-term "tape_write"))
(defun ts-lpos-tape-no-write-guard ()
 (m5d-vg-test '=== (ts-lpos-tape-write-contact) 0))

(defun ts-lpos-tape-memory-form (next)
 (ts-add-reg '("tape_ram" . "ram_MEM") next))
(defun ts-lpos-tape-write-mux ()
 (ts-head-activation-argument 1 (ts-lpos-tape-memory-form t)))
(defun ts-lpos-tape-actual-enable ()
 (ts-head-activation-argument 0 (ts-lpos-tape-write-mux)))
(defun ts-lpos-tape-actual-branch ()
 (ts-head-activation-argument 1 (ts-lpos-tape-write-mux)))
(defun ts-lpos-tape-write-shape ()
 (svex-call 'concat (list 18432
  (svex-call '?* (list (ts-lpos-tape-actual-enable) (ts-lpos-tape-actual-branch) (ts-lpos-tape-memory-form nil)))
  0)))


(local (defthmd ts-lpos-tape-memory-has-the-fitted-write-mux
 (equal (ts-lpos-tape-memory-form t) (ts-lpos-tape-write-shape))
 :hints (("Goal" :in-theory (union-theories '((:e ts-lpos-tape-memory-form) (:e ts-lpos-tape-write-shape)) (theory 'minimal-theory))))))

(defun ts-lpos-tape-guarded-enable ()
 (ts-qd-selected (ts-lpos-tape-no-write-guard) (ts-lpos-tape-actual-enable)))
(defun ts-lpos-no-tape-write () 0)
(ts-factor-compare (ts-lpos-tape-guarded-enable) (ts-lpos-no-tape-write)
                      ts-lpos-disabled-contact-disables-the-fitted-tape-write-mux)

(defun ts-lpos-busy-idle-sampler ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-control-core-busy-form) 1)
                   (m5d-vg-test '=== (ts-control-phase-form) 0))))
(defun ts-lpos-tape-no-busy-write-form ()
 (ts-qd-selected (ts-lpos-busy-idle-sampler) (ts-lpos-tape-write-contact)))
(ts-factor-compare (ts-lpos-tape-no-busy-write-form) (ts-lpos-no-tape-write)
                      ts-lpos-fitted-core-busy-with-idle-sampler-disables-the-tape-store)


(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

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

(local (defthmd ts-kcell-selected-write
 (implies (bitp (svex-eval en env))
   (equal (svex-eval (svex-call '?* (list en yes no)) env) (if (equal (svex-eval en env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-?* 3vec-?* 4vec-fix)))))

(local (defthmd ts-lpos-tape-enable-when-write-is-off
 (implies (equal (svex-eval (ts-lpos-tape-write-contact) env) 0)
   (equal (svex-eval (ts-lpos-tape-actual-enable) env) 0))
 :hints (("Goal" :use (ts-lpos-disabled-contact-disables-the-fitted-tape-write-mux)
   :in-theory (union-theories '(ts-lpos-tape-guarded-enable ts-lpos-tape-no-write-guard
      ts-lpos-no-tape-write ts-kpage-known-equality ts-kpage-select-true ts-row-eval-of-integer (:e integerp))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-tape-no-write-while-busy-before-sampling
 (implies (and (equal (svex-eval (ts-control-core-busy-form) env) 1)
               (equal (svex-eval (ts-control-phase-form) env) 0))
   (equal (svex-eval (ts-lpos-tape-write-contact) env) 0))
 :hints (("Goal" :use (ts-lpos-fitted-core-busy-with-idle-sampler-disables-the-tape-store)
   :in-theory (union-theories '(ts-lpos-tape-no-busy-write-form ts-lpos-busy-idle-sampler
      ts-lpos-no-tape-write ts-kpage-known-equality ts-kpage-eval-bitand ts-kpage-select-true ts-row-eval-of-integer
      m5d-vg-all car-cons cdr-cons endp (:e endp) (:e car) (:e cdr) (:e consp) (:e 4vec-bitand) (:e integerp) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-tape-ram-evaluation-without-write
 (implies (equal (svex-eval (ts-lpos-tape-write-contact) env) 0)
  (equal (svex-eval (ts-lpos-tape-memory-form t) env)
         (4vec-concat 18432 (svex-eval (ts-lpos-tape-memory-form nil) env) 0)))
 :hints (("Goal" :use (ts-lpos-tape-memory-has-the-fitted-write-mux ts-lpos-tape-enable-when-write-is-off
    (:instance ts-kcell-selected-write (en (ts-lpos-tape-actual-enable)) (yes (ts-lpos-tape-actual-branch))
       (no (ts-lpos-tape-memory-form nil))))
  :in-theory (union-theories '(ts-lpos-tape-memory-has-the-fitted-write-mux ts-lpos-tape-write-shape ts-row-eval-constant-width-concat ts-row-eval-of-integer
     (:e bitp) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-tape-word-ignores-unused-high-memory
 (implies (unsigned-byte-p 7 pos)
  (equal (4vec-part-select (* 9 pos) 9 (4vec-concat 18432 (4vec-concat 18432 word 0) (4vec-x)))
         (4vec-part-select (* 9 pos) 9 (4vec-concat 18432 word (4vec-x)))))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
             2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p integer-range-p
             bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
           (ash expt floor mod logbitp loghead logtail logapp)))
 (acl2::logbitp-reasoning :prune-examples nil))))

(defthmd ts-lpos-each-tape-word-is-unchanged-on-a-fitted-edge-with-no-tape-store
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 7 pos)
               (equal (svex-eval (ts-lpos-tape-write-contact) env) 0))
   (equal (ts-ti-word pos (ts-row-state-after prior pin)) (ts-ti-word pos prior))))
 :hints (("Goal" :use (
    (:instance ts-row-state-form-denotes-actual-observed-clock (name '("tape_ram" . "ram_MEM"))
       (rst (car pin)) (rx (cadr pin)))
    (:instance ts-kpage-old-register-lookup (p pin) (path '("tape_ram" . "ram_MEM")))
    (:instance ts-lpos-tape-word-ignores-unused-high-memory
       (word (svex-env-lookup (s14-public-register-key '("tape_ram" . "ram_MEM")) prior)))
    (:instance ts-lpos-tape-ram-evaluation-without-write (env (ts-qn-env pin prior))))
  :in-theory (union-theories '(ts-ti-word ts-lpos-tape-memory-form ts-add-reg ts-qn-env ts-qn-bits-p
       ts-row-state-after ts-head-clock-state-after-uses-the-two-pin-bits (:e ts-head-weight-path-compatible-p)
       acl2::commutativity-of-* (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-tailphase-program-counter
 (implies (and (ts-body-canonical-active-p (ts-body-state env)) (< (nth 2 (ts-body-state env)) 99)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (integerp (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99)))
 :hints (("Goal" :use (ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor)
   :in-theory (union-theories '(ts-engine-active-p ts-product-clock-defined-operands-p ts-body-cursor-order ts-body-cursor-forms
      ts-body-state unsigned-byte-p integer-range-p nth car-cons cdr-cons endp (:e zp) (:e binary-+) (:e expt) (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailphase-one-reached-clock
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
      (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
      (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0))
   (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin (cdr pins) q) (ts-row-state-after prior (car pins)))) 0))
 :hints (("Goal" :use ((:instance ts-tailphase-any-live-clock-with-the-program-before-vocabulary-scoring-keeps-the-sampler-idle
        (p (car pins)) (q (ts-tailphase-first-pin (cdr pins) q)))
     (:instance ts-tailphase-program-counter (env (ts-qn-env (car pins) prior))))
   :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   :in-theory (union-theories '(ts-control-live-phase-p ts-body-current ts-qn-bits-p ts-qn-env ts-tailphase-first-pin endp (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-busy-is-the-first-model-coordinate
 (implies (ts-body-canonical-active-p (ts-body-state env))
  (equal (svex-eval (ts-control-core-busy-form) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-body-canonical-active-p ts-body-state ts-launch-observe
      ts-head-clock-field nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e equal))
     (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-one-reached-pre-scoring-edge-keeps-every-tape-word
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
        (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
        (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0)
        (unsigned-byte-p 7 probe))
  (equal (ts-ti-word probe (ts-row-state-after prior (car pins))) (ts-ti-word probe prior)))
 :hints (("Goal" :use (
    (:instance ts-lpos-busy-is-the-first-model-coordinate (env (ts-qn-env (car pins) prior)))
    (:instance ts-lpos-tape-no-write-while-busy-before-sampling (env (ts-qn-env (car pins) prior)))
    (:instance ts-lpos-each-tape-word-is-unchanged-on-a-fitted-edge-with-no-tape-store (pos probe) (pin (car pins))))
   :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   :in-theory (union-theories '(ts-body-current ts-qn-bits-p ts-qn-env ts-tailphase-first-pin endp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-the-live-model-prefix-before-scoring-retains-every-tape-word
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0)
       (unsigned-byte-p 7 probe))
   (equal (ts-ti-word probe (ts-row-replay pins prior)) (ts-ti-word probe prior)))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
   :in-theory (union-theories '((:induction ts-run-induct) ts-row-replay ts-tailphase-first-pin
       ts-run-before-head-p ts-run-contacts-p endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement
       ts-tailphase-one-reached-clock ts-lpos-one-reached-pre-scoring-edge-keeps-every-tape-word)
       :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (ts-row-replay pins prior))
       :in-theory (union-theories '(endp ts-tailphase-first-pin) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-fb-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defun ts-lpos-start-and-take (n s pins prior)
 (if (or (zp n) (endp pins)) (list s pins prior)
  (ts-lpos-start-and-take (1- n) (ts-body-next-coordinate s) (cdr pins) (ts-row-state-after prior (car pins))))))

(local (defthmd ts-lpos-qualified-history-has-qualified-prefixes
 (implies (and (natp n) (<= n (len pins))
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
  (and (ts-run-before-head-p s (take n pins)) (ts-run-contacts-p (take n pins) prior)))
 :hints (("Goal" :induct (ts-lpos-start-and-take n s pins prior)
    :in-theory (union-theories '((:induction ts-lpos-start-and-take) ts-run-before-head-p ts-run-contacts-p
      take len natp zp endp car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defun ts-lpos-tick-prefix-induct (n m k)
 (if (zp n) (list m k) (ts-lpos-tick-prefix-induct (1- n) (1- m) (1+ k)))))

(local (defthmd ts-lpos-ticks-restrict-to-a-prefix
 (implies (and (natp n) (natp m) (natp k) (<= n m))
  (equal (take n (ts-fb-ticks m k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-lpos-tick-prefix-induct n m k)
   :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))

(local (defthmd ts-lpos-first-sample-of-any-nonempty-tick-list
 (implies (and (posp n) (natp k))
  (equal (ts-tailphase-first-pin (ts-fb-ticks n k pins) q) (nth k pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n k pins))
   :in-theory (union-theories '(ts-tailphase-first-pin natp posp zp car-cons (:e consp) (:e equal))
       (theory 'minimal-theory))))))

(local (defthmd ts-lpos-tick-list-shape
 (implies (posp n) (and (consp (ts-fb-ticks n 0 raw)) (equal (car (ts-fb-ticks n 0 raw)) (nth 0 raw))))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 raw))
   :in-theory (union-theories '(posp zp car-cons (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lpos-physical-body-at-entry-reads-only-the-first-pin
 (implies (and (consp short) (consp long) (equal (car short) (car long)))
   (equal (ts-body-current short prior) (ts-body-current long prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-current) (theory 'minimal-theory))))))

(local (defthmd ts-lpos-the-clock-history-preserves-tape-through-any-pre-scoring-prefix
 (let ((pins (ts-fb-ticks n 0 raw)))
  (implies (and (posp n) (natp i) (<= i n) (unsigned-byte-p 7 probe)
                (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
                (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
                (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 raw) prior)) 0))
     (equal (ts-ti-word probe (ts-mp-state-at i raw prior)) (ts-ti-word probe prior))))
 :hints (("Goal" :cases ((equal i 0)) :use ((:instance ts-fb-length (k 0) (pins raw))
    (:instance ts-lpos-qualified-history-has-qualified-prefixes (n i) (pins (ts-fb-ticks n 0 raw)))
    (:instance ts-lpos-ticks-restrict-to-a-prefix (n i) (m n) (k 0) (pins raw))
    (:instance ts-lpos-physical-body-at-entry-reads-only-the-first-pin (short (ts-fb-ticks i 0 raw)) (long (ts-fb-ticks n 0 raw)))
    (:instance ts-lpos-first-sample-of-any-nonempty-tick-list (n i) (k 0) (pins raw))
    (:instance ts-lpos-tick-list-shape (n i) (raw raw))
    (:instance ts-lpos-tick-list-shape (n n) (raw raw))
    (:instance ts-lpos-first-sample-of-any-nonempty-tick-list (n n) (k 0) (pins raw))
    (:instance ts-lpos-the-live-model-prefix-before-scoring-retains-every-tape-word (pins (ts-fb-ticks i 0 raw)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n i) (k 0) (pins raw)))
  :expand ((ts-mp-state-at 0 raw prior))
  :in-theory (union-theories '(natp posp zp ts-tailphase-first-pin (:e binary-+) (:e zp) (:e natp) (:e <) (:e equal)
      acl2::unicity-of-0 fix-of-number) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(defun-sk ts-lpos-tape-snapshot-p (start limit prior tape)
 (forall pos (implies (and (unsigned-byte-p 7 pos) (<= start pos) (<= pos limit))
  (and (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape)))))
 :rewrite :direct)

(defun-sk ts-lpos-tape-window-p (start limit n pins prior tape)
 (forall (i pos)
  (implies (and (natp i) (<= i n) (unsigned-byte-p 7 pos) (<= start pos) (<= pos limit))
    (and (unsigned-byte-p 9 (nth pos tape))
         (equal (ts-ti-word pos (ts-mp-state-at i pins prior)) (nth pos tape)))))
 :rewrite :direct)

(defthmd ts-lpos-the-actual-snapshot-stays-valid-through-the-pre-scoring-history
 (let ((pins (ts-fb-ticks n 0 raw)))
 (implies (and (posp n) (equal coord (ts-body-current pins prior)) (ts-body-canonical-active-p coord)
       (ts-run-before-head-p coord pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 raw) prior)) 0)
       (ts-lpos-tape-snapshot-p start limit prior tape))
  (ts-lpos-tape-window-p start limit n raw prior tape)))
 :hints (("Goal" :use (
   (:instance ts-lpos-tape-snapshot-p-necc
       (pos (mv-nth 1 (ts-lpos-tape-window-p-witness start limit n raw prior tape))))
   (:instance ts-lpos-the-clock-history-preserves-tape-through-any-pre-scoring-prefix
       (s coord)
       (i (mv-nth 0 (ts-lpos-tape-window-p-witness start limit n raw prior tape)))
       (probe (mv-nth 1 (ts-lpos-tape-window-p-witness start limit n raw prior tape)))))
  :in-theory (union-theories '(ts-lpos-tape-window-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-a-tape-window-includes-its-first-word
 (implies (and (natp n) (unsigned-byte-p 7 start) (<= start limit)
               (ts-lpos-tape-window-p start limit n pins prior tape))
   (and (unsigned-byte-p 9 (nth start tape)) (equal (ts-ti-word start prior) (nth start tape))))
 :hints (("Goal" :use ((:instance ts-lpos-tape-window-p-necc (i 0) (pos start)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-shifting-a-tape-window-retains-the-matching-inputs
 (let ((tail (nthcdr k pins)) (after (ts-mp-state-at k pins prior)))
  (implies (and (natp k) (natp n) (natp start)
               (ts-lpos-tape-window-p start limit (+ k n) pins prior tape))
   (ts-lpos-tape-window-p (1+ start) limit n tail after tape)))
 :hints (("Goal" :use (
   (:instance ts-lpos-tape-window-p-necc (n (+ k n))
       (i (+ k (mv-nth 0 (ts-lpos-tape-window-p-witness (1+ start) limit n
               (nthcdr k pins) (ts-mp-state-at k pins prior) tape))))
       (pos (mv-nth 1 (ts-lpos-tape-window-p-witness (1+ start) limit n
               (nthcdr k pins) (ts-mp-state-at k pins prior) tape))))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (j (mv-nth 0 (ts-lpos-tape-window-p-witness (1+ start) limit n
               (nthcdr k pins) (ts-mp-state-at k pins prior) tape)))))
  :expand ((ts-lpos-tape-window-p (1+ start) limit n (nthcdr k pins) (ts-mp-state-at k pins prior) tape))
  :in-theory (union-theories '(natp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-lpos-intake-induct (n pos pins prior)
 (if (zp n) (list pos pins prior)
  (let ((clock (ts-lpos-end-clock pos)))
   (ts-lpos-intake-induct (1- n) (1+ pos) (nthcdr clock pins) (ts-mp-state-at clock pins prior))))))

(defthmd ts-lpos-a-stable-tape-window-supplies-all-intake-words-at-their-actual-clocks
 (implies (and (natp pos) (natp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit)
               (ts-lpos-tape-window-p pos limit (ts-lpos-prefix-clock pos n) pins prior tape))
   (ts-lpos-tape-words-p (1+ n) pos pins prior tape))
 :hints (("Goal" :induct (ts-lpos-intake-induct n pos pins prior)
    :in-theory (union-theories '((:induction ts-lpos-intake-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (
    ts-lpos-position-index-in-range ts-lpos-position-prefix-clock-cuts
    (:instance ts-lpos-a-tape-window-includes-its-first-word (start pos) (n (ts-lpos-prefix-clock pos n)))
    (:instance ts-lpos-shifting-a-tape-window-retains-the-matching-inputs
       (start pos) (k (ts-lpos-end-clock pos)) (n (ts-lpos-prefix-clock (1+ pos) (1- n)))))
    :expand ((ts-lpos-tape-words-p (1+ n) pos pins prior tape))
    :in-theory (union-theories '(natp posp zp acl2::fold-consts-in-+ acl2::commutativity-of-+
        acl2::unicity-of-0 fix-of-number (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ((:instance ts-lpos-a-tape-window-includes-its-first-word (start pos) (n 0)))
    :expand ((ts-lpos-prefix-clock pos 0) (ts-lpos-tape-words-p 1 pos pins prior tape)
       (:free (j ps st) (ts-lpos-tape-words-p 0 j ps st tape)))
    :in-theory (union-theories '(natp zp unsigned-byte-p integer-range-p acl2::unicity-of-0
        fix-of-number acl2::commutativity-of-+ (:e expt) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-lpos-nonempty-fitted-prefix-has-positive-length
 (implies (and (natp pos) (posp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (posp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :use (ts-lpos-position-index-in-range ts-lpos-position-prefix-clock-cuts
                       ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
   :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock natp posp)
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-index-difference
 (implies (and (integerp start) (integerp limit))
  (equal (+ start (- limit start)) limit))
 :hints (("Goal" :in-theory (enable acl2::commutativity-2-of-+)))))

(local (defthmd ts-lpos-zero-difference
 (implies (integerp x) (equal (- x x) 0))
 :hints (("Goal" :in-theory (enable acl2::commutativity-2-of-+)))))

(defthmd ts-lpos-the-tape-snapshot-and-live-pre-scoring-prefix-supply-the-terminal-position
 (let* ((n (- limit start)) (k (ts-lpos-prefix-clock start n))
        (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins))
        (physical-prefix (ts-fb-ticks k 0 pins)))
  (implies (and (ts-lpos-tape-p start limit pins prior ram tape)
       (ts-lpos-tape-snapshot-p start limit prior tape)
       (equal coord (ts-body-current physical-prefix prior)) (ts-body-canonical-active-p coord)
       (ts-run-before-head-p coord physical-prefix) (ts-run-contacts-p physical-prefix prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 pins) prior)) 0)
       (ts-nc-live-window-p (+ k 520) pins prior))
     (ts-lpos-tape-p limit limit tail st (ts-lpos-model-prefix n start ram tape) tape)))
 :hints (("Goal" :cases ((equal start limit))
  :use (
   (:instance ts-lpos-tape-domain (pos start))
   (:instance ts-lpos-prefix-clock-is-natural (pos start) (n (- limit start)))
   (:instance ts-lpos-nonempty-fitted-prefix-has-positive-length (pos start) (n (- limit start)))
   (:instance ts-lpos-the-actual-snapshot-stays-valid-through-the-pre-scoring-history
      (raw pins) (n (ts-lpos-prefix-clock start (- limit start))))
   (:instance ts-lpos-a-stable-tape-window-supplies-all-intake-words-at-their-actual-clocks (pos start) (n (- limit start)))
   (:instance ts-lpos-every-fitted-position-prefix-delivers-the-next-tape-entry-and-executable-cache
      (pos start) (n (- limit start))))
  :expand ((:free (pos) (ts-lpos-model-prefix 0 pos ram tape)) (ts-lpos-prefix-clock start 0)
     (ts-mp-state-at 0 pins prior) (nthcdr 0 pins))
  :in-theory (union-theories '(natp posp zp unsigned-byte-p integer-range-p (:e expt) ts-lpos-index-difference ts-lpos-zero-difference acl2::fold-consts-in-+ acl2::commutativity-of-+
     acl2::unicity-of-0 fix-of-number (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
