; The configured session invariant, its current clock, and the registered arithmetic guards.

(in-package "SV")

(include-book "fitted-trained-service-request-clock-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (include-book "std/lists/nth" :dir :system))

(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-indexed-schedule-prefixes-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins))
          (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins)
           :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
 (implies (natp n)
   (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior)
          (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::fix fix-of-number acl2::unicity-of-0 (:e zp) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))

(local (defthmd ts-lpos-prefix-clock-natural
 (implies (and (natp pos) (natp n))
   (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (e/d (ts-lpos-prefix-clock ts-lpos-one-position-clock-is-linear-in-causal-length natp zp)
       (ts-lpos-end-clock))))))

(local (defthmd ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
 (equal (ts-lpos-request-before-scoring-clock cached limit)
        (+ (ts-kfinal-request-last-layer-clock cached limit) 14480))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-last-layer-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock
       ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-a-position-clock-is-natural-for-every-causal-position
 (implies (unsigned-byte-p 7 limit)
   (natp (ts-lpos-end-clock limit)))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
 (let ((k (ts-lpos-prefix-clock cached (- limit cached))))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
     (and (natp k) (natp (+ k 520)) (<= 520 (ts-lpos-end-clock limit)))))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-natural (pos cached) (n (- limit cached))))
   :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-scoring-cut-follows-the-full-last-tape-position
 (let* ((k (ts-lpos-request-terminal-clock cached limit))
        (end (ts-kfinal-request-last-layer-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp k) (natp end) (natp (+ k 520)) (<= (+ k 520) score) (<= end score)
        (equal score (+ k (ts-lpos-end-clock limit) 14480)))))
 :hints (("Goal" :use (ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
                       ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
                       ts-kfinal-a-position-clock-is-natural-for-every-causal-position)
   :in-theory (union-theories '(ts-lpos-request-terminal-clock ts-kfinal-request-last-layer-clock
       natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::associativity-of-+ acl2::fold-consts-in-+ (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-accepted-clock-cuts-for-scoring-and-draw
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (and (equal score (+ 4096 clear)) (equal draw (+ 268288 clear))
       (equal draw (+ 264192 score)) (equal commit (+ 1090 draw))))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
      ts-lpos-request-before-scoring-clock ts-lpos-request-draw-clock ts-lpos-request-commit-clock
      ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-service-the-accepted-clock-cuts-are-natural
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp clear) (natp score) (natp draw))))
 :hints (("Goal" :use (ts-service-the-accepted-clock-cuts-for-scoring-and-draw
                         ts-service-the-scoring-cut-follows-the-full-last-tape-position)
   :in-theory (union-theories '(ts-kfinal-request-clearing-clock natp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-sampled-nth-simplifies-only-on-a-constructed-list
 (equal (nth n (cons x xs)) (if (zp n) x (nth (1- n) xs)))
 :hints (("Goal" :expand ((nth n (cons x xs))) :in-theory (enable nth)))))

(local (defthmd ts-service-the-indexed-score-prefix-has-the-exact-length
 (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defthmd ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
 (implies (and (natp width) (ts-head-weight-path-compatible-p name))
  (equal (svex-eval (ts-launch-word width name nil) (ts-qn-env pin prior))
         (svex-eval (ts-launch-word width name nil) (ts-qn-env nil prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-launch-word ts-qn-env
       s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env
       ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
       car-cons cdr-cons natp (:e cdr) (:e car) (:e equal) (:e mv-nth))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-both-engine-readiness-flags-read-only-registered-state
 (equal (ts-iter-initial-engines-p (list pin) prior) (ts-iter-initial-engines-p nil prior))
 :hints (("Goal" :use (
     (:instance ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       (name (ts-slow-name t :busy)) (width (ts-slow-width t :busy)))
     (:instance ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       (name (ts-slow-name t :valid)) (width (ts-slow-width t :valid)))
     (:instance ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       (name (ts-slow-name t :iteration)) (width (ts-slow-width t :iteration)))
     (:instance ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       (name (ts-slow-name nil :busy)) (width (ts-slow-width nil :busy)))
     (:instance ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       (name (ts-slow-name nil :valid)) (width (ts-slow-width nil :valid)))
     (:instance ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       (name (ts-slow-name nil :iteration)) (width (ts-slow-width nil :iteration)))
     )
    :in-theory (union-theories '(ts-iter-initial-engines-p ts-iter-engine-idle-p ts-slow-state
       ts-slow-field ts-qn-env ts-sampled-clock-an-old-register-word-does-not-use-the-input-pin
       ts-head-weight-path-compatible-p car-cons cdr-cons
       (:e ts-slow-name) (:e ts-slow-width) (:e ts-head-weight-path-compatible-p)
       (:e car) (:e cdr) (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-ready-exponential-unit-supplies-the-cancel-widths
 (implies (ts-dual-lut-ready-p prior)
    (ts-runidle-lut-word-types-p (ts-qn-env pin prior)))
 :hints (("Goal" :use ((:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p pin)))
   :in-theory (union-theories '(ts-dual-lut-idle ts-runidle-lut-word-types-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-the-indexed-vocabulary-state-uses-the-same-next-edge
 (implies (natp k)
   (equal (ts-row-state-after (ts-head-arithmetic-slot-state k pins prior)
                              (list (car (nth k pins)) (cadr (nth k pins))))
          (ts-head-arithmetic-slot-state (1+ k) pins prior)))
 :hints (("Goal" :use (
     (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n k))
     (:instance ts-head-clock-state-after-uses-the-two-pin-bits
         (pins (nth k pins)) (prior (ts-head-arithmetic-slot-state k pins prior))))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defun ts-sampled-clock-arithmetic-ready-p (machine)
 (and (ts-fp-safe-p machine) (ts-iter-initial-engines-p nil machine) (ts-dual-lut-ready-p machine)))

(defthmd ts-sampled-clock-a-reached-vocabulary-clock-keeps-arithmetic-ready
 (implies (and (natp n) (<= n (len pins))
               (ts-head-clock-live-mac-p (ts-head-arithmetic-slot-env 0 pins prior))
               (equal (ts-head-clock-position (ts-head-arithmetic-slot-env 0 pins prior)) 0)
               (ts-head-clock-uncanceled-window-p pins prior 0)
               (ts-sampled-clock-arithmetic-ready-p prior))
   (ts-sampled-clock-arithmetic-ready-p (ts-head-arithmetic-slot-state n pins prior)))
 :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
   :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp
                               (:e natp) (:e equal) (:e integerp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess))
  ("Subgoal *1/2" :use (
    (:instance ts-head-maximum-indexed-head-clock-is-live (n (1- n)))
    (:instance ts-sampled-clock-the-indexed-vocabulary-state-uses-the-same-next-edge (k (1- n)))
    (:instance ts-sampled-clock-both-engine-readiness-flags-read-only-registered-state
        (pin (list (car (nth (1- n) pins)) (cadr (nth (1- n) pins))))
        (prior (ts-head-arithmetic-slot-state (1- n) pins prior)))
    (:instance ts-service-a-live-vocabulary-clock-preserves-all-running-readiness
        (pins nil) (rst (car (nth (1- n) pins))) (rx (cadr (nth (1- n) pins)))
        (prior (ts-head-arithmetic-slot-state (1- n) pins prior))))
   :in-theory (union-theories '(ts-sampled-clock-arithmetic-ready-p ts-head-arithmetic-slot-env
        natp zp acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0
        (:e natp) (:e binary-+) (:e equal) (:e integerp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-head-arithmetic-slot-state natp zp
        (:e natp) (:e zp) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd ts-dual-lut-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-lut-register-word
 (implies (and (natp width) (ts-head-weight-path-compatible-p path))
   (equal (svex-eval (ts-launch-word width path nil) (ts-qn-env p prior))
          (4vec-concat width (svex-env-lookup (s14-public-register-key path) prior) 0)))
 :hints (("Goal" :use (ts-dual-lut-old-register-lookup)
   :in-theory (union-theories '(ts-launch-word ts-add-reg s14-public-limit-term ts-row-eval-constant-width-concat
         ts-row-eval-of-integer natp (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sampled-clock-the-cancel-widths-read-only-registered-state
 (equal (ts-runidle-lut-word-types-p (ts-qn-env p prior))
        (ts-runidle-lut-word-types-p (ts-qn-env nil prior)))
 :hints (("Goal" :expand ((ts-engine-lut-high-word 0) (ts-engine-lut-high-word 1) (ts-engine-lut-high-word 2) (ts-engine-lut-high-word 3) (ts-engine-lut-high-word 4) (ts-engine-lut-high-word 5) (ts-engine-lut-high-word 6) (ts-engine-lut-high-word 7))
  :in-theory (union-theories '(ts-runidle-lut-word-types-p ts-engine-lut-bank ts-exp-field ts-dual-lut-register-word
     ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e ts-head-weight-path-compatible-p) (:e str::natstr)
      (:e string-append) (:e string-append-lst) (:e eql) (:e nfix) car-cons cdr-cons (:e natp) (:e integerp)
      (:e <) (:e consp) (:e cons) (:e car) (:e cdr) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-reached-body-has-the-exponential-widths-for-cancel
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (machine (ts-mp-state-at n pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (<= n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
                (ts-nc-live-window-p n pins start))
   (ts-runidle-lut-word-types-p (ts-qn-env pin machine))))
 :hints (("Goal" :cases ((equal n 0))
   :use (ts-service-the-reached-accepted-body-keeps-the-engine-and-exponential-invariants
         (:instance ts-sampled-clock-a-ready-exponential-unit-supplies-the-cancel-widths
                    (prior (ts-lpos-launched-state rst rx prior)))
         (:instance ts-sampled-clock-the-cancel-widths-read-only-registered-state
                    (p pin) (prior (ts-mp-state-at n pins (ts-lpos-launched-state rst rx prior)))))
   :expand ((ts-mp-state-at 0 pins (ts-lpos-launched-state rst rx prior)))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-exp-at-p ts-exp-matches-p ts-exp-state-ready-p
        ts-runidle-lut-word-types-p ts-qn-env natp posp bitp (:e natp) (:e zp) (:e unsigned-byte-p)
        (:e integerp) (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailbus-take-ticks
 (implies (natp n) (equal (take n (ts-fb-ticks n k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))

(local (defthmd ts-service-draw-clock-has-the-indexed-pin-values
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))



(local (defthmd ts-sampled-clock-the-first-vocabulary-sample-is-indexed-in-the-original-trace
 (implies (posp n)
    (equal (ts-head-arithmetic-slot-env 0 (ts-fb-ticks n k pins) prior)
           (ts-qn-env (nth k pins) prior)))
 :hints (("Goal" :expand ((ts-fb-ticks n k pins) (:free (inputs) (ts-head-arithmetic-slot-state 0 inputs prior)))
    :in-theory (union-theories '(ts-head-arithmetic-slot-env posp natp zp ts-qn-env ts-sampled-nth-simplifies-only-on-a-constructed-list car-cons
       (:e natp) (:e zp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-the-accepted-vocabulary-prefix-maintains-arithmetic-readiness
 (let* ((limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (start (ts-lpos-launched-state rst rx prior)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (natp n) (<= n 262144) (ts-nc-live-window-p (+ score n) pins start))
      (ts-sampled-clock-arithmetic-ready-p (ts-mp-state-at (+ score n) pins start))))
 :hints (("Goal" :cases ((equal n 0))
  :use (
   ts-issue-the-request-entry-has-legal-start-and-limit
   (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) n))
        (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) n))
        (i (1+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-service-draw-clock-has-the-indexed-pin-values
        (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   ts-service-the-reached-scoring-boundary-prepares-both-engines-and-lookup
   ts-service-the-reached-vocabulary-entry-has-typed-active-controls
   (:instance ts-last-live-interval (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (pos 0)
        (history (ts-fb-ticks n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx prior))))
   (:instance ts-service-the-indexed-score-prefix-has-the-exact-length
        (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
   (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
        (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-head-logit-slot-state-replays-the-taken-prefix
        (pins (ts-fb-ticks n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx prior))))
   (:instance ts-tailbus-take-ticks (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
   (:instance ts-sampled-clock-a-reached-vocabulary-clock-keeps-arithmetic-ready
        (pins (ts-fb-ticks n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                   pins (ts-lpos-launched-state rst rx prior)))))
   :in-theory (union-theories '(ts-sampled-clock-arithmetic-ready-p ts-mp-env-at natp posp
      ts-sampled-clock-the-first-vocabulary-sample-is-indexed-in-the-original-trace
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-last-vocabulary-edge-leaves-a-typed-inactive-core
 (let* ((out (ts-head-arithmetic-slot-state 262144 pins prior))
        (after (ts-qn-env q out))
        (head (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (<= 262144 (len pins)) (ts-head-clock-live-mac-p head)
                (equal (ts-head-clock-position head) 0)
                (ts-head-clock-uncanceled-window-p pins prior 0))
    (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
         (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) after))
         (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) after)))))
 :hints (("Goal" :use (
      (:instance ts-head-maximum-indexed-head-clock-is-live (n 262143))
      (:instance ts-head-logit-live-position-decodes-the-physical-cursor
         (env (ts-head-arithmetic-slot-env 262143 pins prior)))
      (:instance ts-sampled-clock-the-indexed-vocabulary-state-uses-the-same-next-edge (k 262143))
      (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :busy)
         (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
         (next-rst (car q)) (next-rx (cadr q)) (prior (ts-head-arithmetic-slot-state 262143 pins prior)))
      (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :pc)
         (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
         (next-rst (car q)) (next-rx (cadr q)) (prior (ts-head-arithmetic-slot-state 262143 pins prior)))
      (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :age)
         (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
         (next-rst (car q)) (next-rx (cadr q)) (prior (ts-head-arithmetic-slot-state 262143 pins prior))))
   :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-qn-env ts-head-clock-model-next
        ts-control-core-busy-form ts-launch-observe ts-head-clock-field
        (:e loghead) (:e logtail) (:e natp) (:e integerp) (:e unsigned-byte-p)
        (:e equal) (:e <) (:e binary-+) (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-the-accepted-head-exits-with-a-typed-ready-core
 (let* ((limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (start (ts-lpos-launched-state rst rx prior)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (ts-nc-live-window-p (+ score 262144) pins start))
      (let* ((out (ts-mp-state-at (+ score 262144) pins start))
             (after (ts-qn-env q out)))
        (and (equal (svex-eval (ts-control-core-busy-form) after) 0)
             (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) after))
             (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) after))
             (ts-sampled-clock-arithmetic-ready-p out)))))
 :hints (("Goal"
  :use (
   ts-issue-the-request-entry-has-legal-start-and-limit
   (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 262144))
        (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 262144))
        (i (1+ (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-service-draw-clock-has-the-indexed-pin-values
        (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-sampled-clock-the-accepted-vocabulary-prefix-maintains-arithmetic-readiness (n 262144))
   ts-service-the-reached-vocabulary-entry-has-typed-active-controls
   (:instance ts-last-live-interval (n 262144) (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (pos 0)
        (history (ts-fb-ticks 262144 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx prior))))
   (:instance ts-service-the-indexed-score-prefix-has-the-exact-length (n 262144)
        (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
   (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 262144)
        (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
   (:instance ts-head-logit-slot-state-replays-the-taken-prefix (n 262144)
        (pins (ts-fb-ticks 262144 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx prior))))
   (:instance ts-tailbus-take-ticks (n 262144) (k (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
   (:instance ts-sampled-clock-the-last-vocabulary-edge-leaves-a-typed-inactive-core
        (pins (ts-fb-ticks 262144 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                   pins (ts-lpos-launched-state rst rx prior)))))
   :in-theory (union-theories '(ts-mp-env-at natp posp
      ts-sampled-clock-the-first-vocabulary-sample-is-indexed-in-the-original-trace
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-cursor-evaluates-bitwise-conjunction
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-sampled-cursor-comparison-of-bounded-integers
 (implies (and (4vec-p val) (member-equal w '(7 8)))
 (iff (equal (4vec-bitand (4vec-bitnot (4vec-< val 0)) (4vec-< val (expt 2 w))) -1)
      (unsigned-byte-p w val)))
 :hints (("Goal" :cases ((integerp val)) :in-theory (union-theories '(4vec-< 4vec-p 4vec->upper 4vec->lower
     2vec->val 2vec-p bool->vec 4vec-bitand 4vec-bitnot 3vec-bitnot 3vec-bitand
     unsigned-byte-p integer-range-p member-equal) (current-theory 's14-public-unsigned-check)) :do-not-induct t))))
(defthmd ts-sampled-cursor-symbolic-test-is-the-unsigned-type
 (implies (member-equal w '(7 8))
  (iff (equal (svex-eval (s14-public-unsigned-check w term) env) -1)
       (unsigned-byte-p w (svex-eval term env))))
 :hints (("Goal" :use ((:instance ts-sampled-cursor-comparison-of-bounded-integers (val (svex-eval term env))))
     :in-theory (set-difference-theories (union-theories '(s14-public-unsigned-check svex-eval svexlist-eval svex-apply) (current-theory 's14-public-unsigned-check)) '(4vec-< 4vec-bitand 4vec-bitnot)) :do-not-induct t)))

(defun ts-sampled-clock-passive-cursor-widths (nextp)
 (m5d-vg-all
    (list (ts-head-clock-sized 8 (if nextp (ts-launch-output :pc) (ts-launch-observe :pc)))
          (ts-head-clock-sized 7 (if nextp (ts-launch-output :age) (ts-launch-observe :age))))))

(local (defthmd ts-sampled-cursor-width-check-reflects-both-field-types
 (equal (svex-eval (ts-sampled-clock-passive-cursor-widths nextp) env)
        (if (and (unsigned-byte-p 8 (svex-eval (if nextp (ts-launch-output :pc) (ts-launch-observe :pc)) env))
                 (unsigned-byte-p 7 (svex-eval (if nextp (ts-launch-output :age) (ts-launch-observe :age)) env)))
          1 0))
 :hints (("Goal" :cases (nextp)
    :in-theory (union-theories '(ts-sampled-clock-passive-cursor-widths m5d-vg-all ts-head-clock-sized
          ts-head-clock-eval-constant-test ts-sampled-cursor-symbolic-test-is-the-unsigned-type
          ts-sampled-cursor-evaluates-bitwise-conjunction ts-row-eval-of-integer
          endp car-cons cdr-cons (:e consp) (:e endp) (:e car) (:e cdr) (:e integerp) (:e member-equal)
          (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-sampled-clock-qualified-passive-cursor-guard (actual)
 (ts-launch-idle-guard
   (ts-qd-selected (ts-sampled-clock-passive-cursor-widths nil)
                 (if actual (ts-sampled-clock-passive-cursor-widths t) 1))))

(ts-factor-compare (ts-sampled-clock-qualified-passive-cursor-guard t)
                   (ts-sampled-clock-qualified-passive-cursor-guard nil)
                   ts-sampled-clock-the-checked-passive-clock-keeps-both-cursor-widths)

(defthmd ts-sampled-clock-passive-cursor-is-typed-on-the-next-edge
 (let ((env (ts-row-edge-env rst rx prior))
       (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx)
          (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env)
          (equal (svex-eval (ts-control-core-busy-form) env) 0)
          (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
          (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env)))
   (and (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) after))
        (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) after)))))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-the-checked-passive-clock-keeps-both-cursor-widths (env (ts-row-edge-env rst rx prior)))
    (:instance ts-launch-the-physical-cursor-observes-each-update (field :pc))
    (:instance ts-launch-the-physical-cursor-observes-each-update (field :age)))
   :in-theory (union-theories '(ts-sampled-clock-qualified-passive-cursor-guard ts-sampled-cursor-width-check-reflects-both-field-types
       ts-launch-idle-guard ts-qd-selected ts-row-eval-of-integer ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
       ts-packet-model-typed-fields-enable-the-circuit-check ts-product-clock-defined-size-makes-the-test-true
       m5d-vg-all ts-row-eval-of-integer ts-sampled-cursor-evaluates-bitwise-conjunction
       endp car-cons cdr-cons (:e 4vec-bitand) (:e member-equal) (:e consp) (:e endp) (:e car) (:e cdr)
       (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-matched-edge-has-the-independent-cancel-decision
 (let* ((pin (car pins)) (env (ts-qn-env pin prior)))
  (implies (and (consp pins) (ts-sampled-clock-current-controls-agree-p pin prior model)
                (ts-link-agreement-p pins prior (nth 0 model) (nth 1 model) (nth 2 model)))
   (equal (svex-eval (ts-control-cancel-form) env)
          (if (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear)) 1 0))))
 :hints (("Goal" :use ((:instance ts-sampled-clock-matched-packet-shape-fixes-cancel-before-token
                               (pin (car pins)) (rest (cdr pins))))
   :in-theory (union-theories '(ts-qn-bits-p ts-qn-env ts-sampled-clock-current-controls-agree-p
       ts-link-core-inputs-p ts-product-clock-defined-operands-p
       car-cons cdr-cons acl2::cons-car-cdr endp (:e natp) (:e binary-append) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-one-indexed-pin-closes-the-next-live-prefix
 (implies (and (natp n) (ts-nc-live-window-p n pins prior)
               (ts-qn-bits-p (nth n pins))
               (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at n pins prior)) 0))
   (ts-nc-live-window-p (1+ n) pins prior))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ n) pins prior))
   :in-theory (union-theories '(natp posp zp fix-of-number acl2::fold-consts-in-+ acl2::unicity-of-0
       (:e natp) (:e zp) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-an-uninterrupted-matched-edge-extends-the-live-request
 (let* ((pin (nth n pins)) (state (ts-mp-state-at n pins prior)) (next (ts-sampled-clock-step pin model)))
  (implies (and (natp n) (ts-nc-live-window-p n pins prior)
                (ts-sampled-clock-current-controls-agree-p pin state model)
                (ts-link-agreement-p (cons pin rest) state (nth 0 model) (nth 1 model) (nth 2 model))
                (posp (nth 5 model))
                (not (member-eq (ts-sampled-clock-packet-kind pin model) '(:reset :clear))))
   (and (ts-nc-live-window-p (1+ n) pins prior)
        (equal (nth 5 next) (1- (nth 5 model))))))
 :hints (("Goal" :use (
    ts-sampled-clock-one-indexed-pin-closes-the-next-live-prefix
    (:instance ts-sampled-clock-a-matched-edge-has-the-independent-cancel-decision
       (pins (cons (nth n pins) rest)) (prior (ts-mp-state-at n pins prior)))
    (:instance ts-sampled-clock-one-more-active-edge-consumes-one-request-clock (pin (nth n pins))))
   :in-theory (union-theories '(ts-sampled-clock-current-controls-agree-p ts-mp-env-at ts-qn-env
        ts-qn-bits-p car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sampled-clock-session-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))

(defthmd ts-sampled-clock-extending-a-matched-prefix-keeps-the-original-replays
 (let* ((obs (ts-sampled-clock-start))
        (fitted (ts-row-replay prefix reset))
        (model (ts-sampled-clock-final prefix obs))
        (whole (append prefix (list pin))))
   (implies (and (ts-sampled-clock-controls-agree-p prefix reset obs)
                 (ts-sampled-clock-current-controls-agree-p pin fitted model))
      (and (ts-sampled-clock-controls-agree-p whole reset obs)
           (equal (ts-row-replay whole reset) (ts-row-state-after fitted pin))
           (equal (ts-sampled-clock-final whole obs) (ts-sampled-clock-step pin model)))))
 :hints (("Goal" :use (
        (:instance ts-sampled-clock-matched-prefixes-compose-on-the-same-physical-history
           (first prefix) (rest (list pin)) (prior reset) (model (ts-sampled-clock-start)))
        (:instance ts-head-logit-replay-of-appended-history
           (left prefix) (right (list pin)) (prior reset))
        (:instance ts-sampled-clock-final-and-packets-compose-over-adjacent-pin-histories
           (first prefix) (rest (list pin)) (model (ts-sampled-clock-start))))
    :expand ((:free (prior model) (ts-sampled-clock-controls-agree-p (list pin) prior model))
             (:free (prior) (ts-row-replay (list pin) prior))
             (:free (model) (ts-sampled-clock-final (list pin) model))
             (:free (prior model) (ts-sampled-clock-controls-agree-p nil prior model))
             (:free (prior) (ts-row-replay nil prior))
             (:free (model) (ts-sampled-clock-final nil model)))
    :in-theory (union-theories '(endp car-cons cdr-cons (:e consp) (:e endp) (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-following-indexed-request-clock-extends-the-same-list
 (implies (natp n)
  (equal (ts-fb-ticks (1+ n) 0 pins)
         (append (ts-fb-ticks n 0 pins) (list (nth n pins)))))
 :hints (("Goal" :use ((:instance ts-issue-indexed-schedule-prefixes-join (a n) (b 1) (k 0)))
    :expand ((ts-fb-ticks 1 n pins) (ts-fb-ticks 0 (1+ n) pins))
    :in-theory (union-theories '(natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       car-cons cdr-cons (:e zp) (:e natp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-reference-hold-clock-extends-a-held-prefix
 (let ((at-edge (ts-sampled-clock-final prefix model)))
  (implies (and (ts-sampled-clock-holds-generator-p prefix model)
               (equal (ts-sampled-clock-packet-kind pin at-edge) :hold))
    (ts-sampled-clock-holds-generator-p (append prefix (list pin)) model)))
 :hints (("Goal" :use ((:instance ts-sampled-clock-held-generator-prefixes-compose-on-the-same-reference-history
                           (first prefix) (rest (list pin))))
    :expand ((ts-sampled-clock-holds-generator-p (list pin) (ts-sampled-clock-final prefix model))
             (:free (model) (ts-sampled-clock-holds-generator-p nil model)))
    :in-theory (union-theories '(endp car-cons cdr-cons (:e consp) (:e endp) (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-following-physical-state-is-the-next-index
 (implies (natp n)
   (equal (ts-row-state-after (ts-mp-state-at n pins prior) (nth n pins))
          (ts-mp-state-at (1+ n) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ n) pins prior))
   :in-theory (union-theories '(natp zp acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0
        (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; The proof remembers the prefix and observer state at the most recent STEP,
; the original suffix of pins, and the number of clocks spent on that request.
; None of this history is an input to the fitted machine.
(defun ts-sampled-request-origin (prefix pin suffix observer)
 (list prefix pin suffix observer 0))

(defun ts-sampled-request-more-elapsed (origin)
 (list (nth 0 origin) (nth 1 origin) (nth 2 origin) (nth 3 origin) (1+ (nth 4 origin))))

(defun ts-sampled-request-live-agreement (origin pins prior observer prefix reset)
 (let* ((before (nth 0 origin))
        (pin (nth 1 origin))
        (raw (nth 2 origin))
        (initial (nth 3 origin))
        (n (nth 4 origin))
        (regs (nth 1 initial))
        (cached (nth 4 initial))
        (tape (nth 3 initial))
        (launch-prior (ts-row-replay before reset))
        (start (ts-lpos-launched-state (car pin) (cadr pin) launch-prior))
        (end (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
        (ticks (ts-fb-ticks n 0 raw))
        (launch-prefix (append before (list pin))))
   (and (ts-qn-bits-p pin) (equal pin (list (car pin) (cadr pin)))
        (natp n) (< n end) (equal (nth 5 observer) (- end n))
        (equal observer (ts-sampled-clock-final prefix (ts-sampled-clock-start)))
        (equal prefix (append launch-prefix ticks))
        (equal prior (ts-mp-state-at n raw start))
        (equal pins (nthcdr n raw)) (equal (nth 3 observer) tape)
        (ts-link-core-history-p before reset)
        (ts-lpos-request-entry-p (car pin) (cadr pin) launch-prior
             (nth 0 initial) regs (nth 2 initial) cached raw tape)
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) launch-prior tape)
        (ts-nc-live-window-p n raw start)
        (ts-sampled-clock-holds-generator-p ticks (ts-sampled-clock-final launch-prefix (ts-sampled-clock-start))))))

(defun ts-sampled-fitted-tape-agrees-p (prior observer)
 (let* ((tape (nth 3 observer)) (cached (nth 4 observer)))
   (and (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape)
        (ts-kframe-cache-prefix-agrees-p cached 0 prior (ts-lpos-model-prefix cached 0 nil tape) tape))))

(defun ts-sampled-session-ready-p (pin prior observer)
 (let ((env (ts-qn-env pin prior)))
   (and (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (equal (svex-eval (ts-control-phase-form) env) 0)
        (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
        (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
        (ts-sampled-clock-arithmetic-ready-p prior)
        (ts-sampled-fitted-tape-agrees-p prior observer))))

(defun ts-sampled-session-invariant (pins prior observer prefix origin reset)
 (and (equal prior (ts-row-replay prefix reset))
      (equal observer (ts-sampled-clock-final prefix (ts-sampled-clock-start)))
      (ts-sampled-clock-controls-agree-p prefix reset (ts-sampled-clock-start))
      (ts-launch-agreement pins prior (nth 0 observer) (nth 1 observer) (nth 2 observer) (nth 4 observer))
      (ts-sampled-clock-tape-geometry-p observer)
      (natp (nth 5 observer))
      (if (zp (nth 5 observer))
          (ts-sampled-session-ready-p (car pins) prior observer)
          (ts-sampled-request-live-agreement origin pins prior observer prefix reset))))

(defun ts-sampled-session-next-origin (pins observer prefix origin)
 (let ((pin (car pins)))
  (cond ((ts-sampled-clock-launches-p pin observer)
         (ts-sampled-request-origin prefix pin (cdr pins) observer))
        ((and (< 1 (nfix (nth 5 observer)))
              (not (member-eq (ts-sampled-clock-packet-kind pin observer) '(:reset :clear))))
         (ts-sampled-request-more-elapsed origin))
        (t nil))))

(local (defthmd ts-sampled-clock-the-draw-history-has-the-reset-reference-uart
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (ref (ts-sampled-clock-start))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit raw)))
  (implies (and (bitp first-rx) (bitp rst) (bitp rx)
                (ts-link-core-history-p serial-prefix reset))
    (ts-link-agreement-p history reset (nth 0 ref) (nth 1 ref) (nth 2 ref))))
 :hints (("Goal" :cases ((consp serial-prefix))
   :use ((:instance ts-link-reset-establishes-joint-receiver-parser-and-transmitter-agreement
             (prior powerup) (pins (ts-lpos-request-serial-history serial-prefix rst rx cached limit raw))))
   :expand ((ts-link-core-history-p serial-prefix (ts-row-state-after powerup (list 0 first-rx))))
   :in-theory (union-theories '(ts-lpos-request-serial-history binary-append endp nth car-cons cdr-cons
        (:e ts-sampled-clock-start) (:e acl2::tp-rx-reset) (:e zp) (:e binary-+) (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-a-reached-live-session-edge-matches-the-reference
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (pin (car pins)))
  (implies (and (bitp first-rx) (consp pins) (ts-qn-bits-p pin)
                (ts-sampled-session-invariant pins prior model prefix origin reset)
                (posp (nth 5 model)))
    (ts-sampled-clock-current-controls-agree-p pin prior model)))
 :hints (("Goal" :use (
    (:instance ts-sampled-clock-the-draw-history-has-the-reset-reference-uart
         (serial-prefix (nth 0 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin)))
         (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin)))) (raw (nth 2 origin)))
    (:instance ts-service-a-reached-accepted-edge-matches-the-reference-until-the-deadline
         (serial-prefix (nth 0 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin)))
         (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
         (cached (nth 4 (nth 3 origin))) (tape (nth 3 (nth 3 origin)))
         (n (nth 4 origin)) (pins (nth 2 origin)) (rest (cdr pins))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-request-live-agreement
        ts-launch-agreement ts-link-agreement-p ts-qn-bits-p posp zp acl2::car-of-nthcdr acl2::cons-car-cdr car-cons cdr-cons
        (:e equal) (:e consp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-a-reached-session-edge-matches-the-reference
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (pin (car pins)))
  (implies (and (bitp first-rx) (consp pins) (ts-qn-bits-p pin)
                (ts-sampled-session-invariant pins prior model prefix origin reset))
    (ts-sampled-clock-current-controls-agree-p pin prior model)))
 :hints (("Goal" :cases ((equal (nth 5 model) 0))
   :use (ts-sampled-clock-a-reached-live-session-edge-matches-the-reference
         (:instance ts-sampled-clock-the-idle-hardware-and-model-agree-on-the-current-serial-edge
               (pin (car pins))))
   :in-theory (union-theories '(ts-sampled-session-invariant ts-sampled-session-ready-p
       ts-qn-bits-p posp zp natp (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-known-reset-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-service-true-reset-guard-selects-its-value
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))


(local (defthmd ts-service-zero-reset-input-asserts-cancel
 (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env 0 rx prior)) 1)
 :hints (("Goal" :use (
        (:instance ts-runidle-the-fitted-service-reset-asserts-cancel (env (ts-row-edge-env 0 rx prior)))
        (:instance ts-rng-reset-contact-is-the-qualified-service-pin (rst 0)))
   :in-theory (union-theories '(ts-runidle-reset-cancel-contact ts-runidle-reset-guard
     ts-service-known-reset-equality ts-service-true-reset-guard-selects-its-value
     ts-row-eval-of-integer (:e bitp) (:e integerp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-sampled-clock-the-configured-startup-establishes-the-session-invariant
 (let* ((boot (ts-configured-first-rise powerup fall-first row))
        (reset (mv-nth 0 boot))
        (obs (ts-sampled-clock-start)))
   (implies (and (acl2::s14-pu-row-p row) (consp pins) (ts-qn-bits-p (car pins)))
      (ts-sampled-session-invariant pins reset obs nil nil reset)))
 :hints (("Goal" :use (
    ts-service-configured-startup-establishes-idle-tape-and-serial-state
    (:instance ts-runidle-configured-power-up-supplies-the-first-arithmetic-ready-state (pins nil))
    (:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
    (:instance ts-service-zero-reset-input-asserts-cancel (rx (cadddr row)) (prior (ts-machine-cold powerup)))
    (:instance ts-service-cancel-clears-the-registered-layer-and-sampler-controls
         (env (ts-row-edge-env 0 (cadddr row) (ts-machine-cold powerup))))
    (:instance ts-launch-the-physical-cursor-observes-each-update (field :pc)
         (rst 0) (rx (cadddr row)) (prior (ts-machine-cold powerup)) (next-rst (caar pins)) (next-rx (cadar pins)))
    (:instance ts-launch-the-physical-cursor-observes-each-update (field :age)
         (rst 0) (rx (cadddr row)) (prior (ts-machine-cold powerup)) (next-rst (caar pins)) (next-rx (cadar pins)))
    (:instance ts-launch-the-physical-cursor-observes-each-update (field :fault)
         (rst 0) (rx (cadddr row)) (prior (ts-machine-cold powerup)) (next-rst (caar pins)) (next-rx (cadar pins)))
    (:instance ts-service-an-empty-cache-prefix-does-not-depend-on-fitted-memory
         (prior (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
         (ram (ts-lpos-model-prefix 0 0 nil nil)) (tape nil)))
   :expand ((:free (prior) (ts-row-replay nil prior))
            (:free (obs) (ts-sampled-clock-final nil obs))
            (:free (prior obs) (ts-sampled-clock-controls-agree-p nil prior obs)))
   :in-theory (union-theories '(ts-configured-first-rise ts-row-state-after acl2::s14-pu-row-p ts-sampled-session-invariant
       ts-sampled-session-ready-p ts-sampled-clock-arithmetic-ready-p ts-sampled-fitted-tape-agrees-p
       ts-sampled-clock-tape-geometry-p ts-launch-agreement ts-launch-idle-fault-free-p ts-launch-observe
       ts-head-clock-field ts-qn-bits-p ts-qn-env endp nfix natp posp zp nth car-cons cdr-cons mv-nth
       (:e ts-sampled-clock-start) (:e acl2::tp-rx-reset) (:e mv-nth) (:e len) (:e true-listp)
       (:e natp) (:e nfix) (:e zp) (:e bitp) (:e posp) (:e unsigned-byte-p) (:e equal) (:e binary-+)
       (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-sampled-passive-core-ready-p (pin prior)
 (let ((env (ts-qn-env pin prior)))
   (and (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
        (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
        (ts-sampled-clock-arithmetic-ready-p prior))))

(defun ts-sampled-session-tail-ready-p (pins prior observer origin)
 (let* ((initial (nth 3 origin))
        (limit (ts-lpos-request-limit (nth 1 initial)))
        (boundary (+ 262144 (ts-lpos-request-before-scoring-clock (nth 4 initial) limit))))
   (implies (and (posp (nth 5 observer)) (<= boundary (nth 4 origin)))
     (ts-sampled-passive-core-ready-p (car pins) prior))))

(defun ts-sampled-session-reachable-p (pins prior observer prefix origin reset)
 (and (ts-sampled-session-invariant pins prior observer prefix origin reset)
      (ts-sampled-session-tail-ready-p pins prior observer origin)))

(defthmd ts-sampled-clock-a-live-session-has-the-exponential-widths-for-cancel
 (let ((env (ts-qn-env (car pins) prior)))
  (implies (and (ts-sampled-session-reachable-p pins prior observer prefix origin reset)
                (posp (nth 5 observer)))
    (ts-runidle-lut-word-types-p env)))
 :hints (("Goal" :cases (
      (<= (+ 262144 (ts-lpos-request-before-scoring-clock (nth 4 (nth 3 origin))
                                     (ts-lpos-request-limit (nth 1 (nth 3 origin))))) (nth 4 origin))
      (<= (nth 4 origin) (ts-lpos-request-before-scoring-clock (nth 4 (nth 3 origin))
                                     (ts-lpos-request-limit (nth 1 (nth 3 origin))))))
   :use (
      (:instance ts-sampled-clock-a-ready-exponential-unit-supplies-the-cancel-widths (pin (car pins)))
      (:instance ts-sampled-clock-a-reached-body-has-the-exponential-widths-for-cancel
        (n (nth 4 origin)) (pin (car pins)) (pins (nth 2 origin))
        (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin))) (prior (ts-row-replay (nth 0 origin) reset))
        (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
        (cached (nth 4 (nth 3 origin))) (tape (nth 3 (nth 3 origin))))
      (:instance ts-sampled-clock-the-accepted-vocabulary-prefix-maintains-arithmetic-readiness
        (n (- (nth 4 origin) (ts-lpos-request-before-scoring-clock (nth 4 (nth 3 origin)) (ts-lpos-request-limit (nth 1 (nth 3 origin))))))
        (pins (nth 2 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin))) (prior (ts-row-replay (nth 0 origin) reset))
        (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
        (cached (nth 4 (nth 3 origin))) (tape (nth 3 (nth 3 origin))))
      (:instance ts-issue-the-request-entry-has-legal-start-and-limit
        (pins (nth 2 origin)) (rst (car (nth 1 origin))) (rx (cadr (nth 1 origin))) (prior (ts-row-replay (nth 0 origin) reset))
        (receiver (nth 0 (nth 3 origin))) (regs (nth 1 (nth 3 origin))) (transmitter (nth 2 (nth 3 origin)))
        (cached (nth 4 (nth 3 origin))) (tape (nth 3 (nth 3 origin))))
      (:instance ts-service-the-accepted-clock-cuts-are-natural
        (cached (nth 4 (nth 3 origin))) (limit (ts-lpos-request-limit (nth 1 (nth 3 origin))))))
   :in-theory (union-theories '(ts-sampled-session-reachable-p ts-sampled-session-invariant
      ts-sampled-request-live-agreement ts-sampled-session-tail-ready-p ts-sampled-passive-core-ready-p
      ts-sampled-clock-arithmetic-ready-p posp natp zp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
      acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::inverse-of-+
      (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
