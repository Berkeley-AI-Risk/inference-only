; Carry the full fitted tape from an accepted launch to the exact sampled append.
(in-package "SV")
(include-book "fitted-trained-flat-sampler-tape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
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

(local (defthmd ts-lpos-sampler-clock-arithmetic-strict
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lpos-commit-clock pos)) (natp (ts-lpos-draw-clock pos)) (natp (ts-lpos-phase-clock pos))
       (< (ts-lpos-end-clock pos) (ts-lpos-commit-clock pos))
       (equal (+ (ts-lpos-fifth-projection-clock pos) 690145) (1- (ts-lpos-commit-clock pos)))))
 :hints (("Goal" :use (ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
    :in-theory (e/d (ts-lpos-commit-clock ts-lpos-draw-clock ts-lpos-phase-clock ts-lpos-end-clock
        ts-lpos-fifth-projection-clock ts-lfront-layer-clock natp) (ts-lpos-fifth-normalizer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lpos-request-clock-arithmetic
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
  (let* ((k (ts-lpos-request-terminal-clock cached limit)) (proj (ts-lpos-request-projection-clock cached limit))
         (score (ts-lpos-request-before-scoring-clock cached limit)) (commit (ts-lpos-request-commit-clock cached limit)))
   (and (natp k) (natp proj) (natp score) (natp commit) (natp (+ k 520)) (natp (+ k (ts-lpos-end-clock limit)))
     (<= k proj) (<= k score) (<= (+ k 520) commit) (<= (+ k (ts-lpos-end-clock limit)) commit))))
 :hints (("Goal" :use (
    (:instance ts-lpos-prefix-clock-is-natural (pos cached) (n (- limit cached)))
    (:instance ts-lpos-clock-arithmetic (pos limit))
    (:instance ts-lpos-layer-clock-is-natural-and-covers-its-prefix (pos limit))
    (:instance ts-lpos-sampler-clock-arithmetic-strict (pos limit)))
  :in-theory (e/d (ts-lpos-request-terminal-clock ts-lpos-request-projection-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-commit-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock ts-lpos-commit-clock natp
       unsigned-byte-p integer-range-p)
    (ts-lpos-fifth-normalizer-clock ts-lpos-prefix-clock ts-lfront-layer-clock ts-lfront-output-clock))
  :do-not-induct t))))

(local (defthmd ts-lpos-the-accepted-request-length-and-clock-cuts
 (let* ((limit (ts-lpos-request-limit regs)) (k (ts-lpos-request-terminal-clock cached limit))
        (proj (ts-lpos-request-projection-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
   (and (equal limit (1- (len tape))) (unsigned-byte-p 7 limit)
       (natp k) (natp proj) (natp score) (natp commit) (natp (+ k 520)) (natp (+ k (ts-lpos-end-clock limit)))
       (<= k proj) (<= k score) (<= (+ k 520) commit) (<= (+ k (ts-lpos-end-clock limit)) commit))))
 :hints (("Goal" :use ((:instance ts-lpos-request-clock-arithmetic (limit (ts-lpos-request-limit regs))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit acl2::loghead-identity
      unsigned-byte-p integer-range-p posp natp (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))


(local (defthmd ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
 (implies (natp clear)
   (equal (append (append serial-prefix (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
                     (ts-fb-ticks 268288 0 (nthcdr clear pins)))
          (append serial-prefix (cons (list rst rx) (ts-fb-ticks (+ clear 268288) 0 pins)))))
 :hints (("Goal" :use (
    (:instance ts-tailframe-shift-ticks (n 268288) (j 0) (k clear))
    (:instance ts-tailframe-join (a clear) (b 268288) (k 0))
    (:instance ts-tailframe-append-associative
       (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
       (c (ts-fb-ticks 268288 0 (nthcdr clear pins)))))
  :in-theory (union-theories '(binary-append acl2::unicity-of-0 fix-of-number
    car-cons cdr-cons (:e endp) (:e consp) (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw
 (equal (+ 268288 (ts-kfinal-request-clearing-clock cached limit))
        (ts-lpos-request-draw-clock cached limit))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
     ts-lpos-request-draw-clock ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock
     ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-the-qualified-request-supplies-the-ready-sampler-frame
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (clear (ts-kfinal-request-clearing-clock cached limit)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-last-ready-p (nthcdr clear pins) (ts-mp-state-at clear pins start))))
 :hints (("Goal" :use (
    (:instance ts-kfinal-request-clearing-clock-cuts (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-the-accepted-step-keeps-the-sampler-idle-up-through-scoring-entry
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-the-live-accepted-request-supplies-uart-controls-until-the-draw
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
       (clear (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
      (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 0 pins)))
      (prior (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
       (prefix (append serial-prefix (cons (list rst rx) (ts-fb-ticks (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) 0 pins))))
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (k 0)
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :in-theory (union-theories '(ts-last-ready-p ts-rng-words-p ts-lpos-launched-state
       ts-head-logit-replay-of-appended-history ts-ft-shifting-the-input-to-any-clock-preserves-its-observations ts-tailframe-zero
       ts-row-replay car-cons cdr-cons endp (:e endp) (:e consp) (:e car) (:e cdr)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0
       fix-of-number natp (:compound-recognizer acl2::natp-compound-recognizer)
       (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tape-active-ticked-intervals-join-on-the-original-trace
 (implies (and (natp k) (natp a) (natp b)
     (ts-tape-active-history-p (ts-fb-ticks a k pins) (ts-mp-state-at k pins prior))
     (ts-tape-active-history-p (ts-fb-ticks b (+ k a) pins) (ts-mp-state-at (+ k a) pins prior)))
   (ts-tape-active-history-p (ts-fb-ticks (+ a b) k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :use (ts-tape-join-ticks
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n a))
    (:instance ts-tape-active-history-composes-over-adjacent-clocks
       (a (ts-fb-ticks a k pins)) (b (ts-fb-ticks b (+ k a) pins)) (prior (ts-mp-state-at k pins prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))

(local (defthmd ts-tape-accepted-pre-scoring-interval-is-an-active-history
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit)) (history (ts-fb-ticks score 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins))
    (ts-tape-active-history-p history start)))
 :hints (("Goal" :use (
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
       (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance bitops::unsigned-byte-p-of-loghead (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs))))
    (:instance ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle
       (q (ts-tailphase-first-pin (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins) nil)))
    (:instance ts-tape-the-whole-qualified-program-prefix-keeps-the-tape
        (s (ts-run-initial cached (ts-lpos-request-limit regs))) (q nil)
        (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
        (prior (ts-lpos-launched-state rst rx prior))))
  :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-precursor-p ts-lpos-launched-state ts-lpos-request-limit
        ts-qn-env bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-request-commit-cuts-to-its-last-unchanged-tape-clock
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit)) (end (ts-lpos-request-commit-clock cached limit)))
  (and (equal (+ clear 4096) score) (equal (+ score 265281) (1- end))))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
        ts-lpos-request-before-scoring-clock ts-lpos-request-commit-clock ts-lpos-request-projection-clock
        ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-tape-the-accepted-sampler-interval-is-an-active-history
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start))
    (ts-tape-active-history-p (ts-fb-ticks 265281 score pins) (ts-mp-state-at score pins start))))
 :hints (("Goal" :use (
     ts-kfinal-the-qualified-request-supplies-the-ready-sampler-frame
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (j 0)
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     (:instance ts-kfinal-request-clearing-clock-cuts
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-tape-request-commit-cuts-to-its-last-unchanged-tape-clock (limit (ts-lpos-request-limit regs)))
     (:instance ts-kfinal-an-accepted-step-attaches-the-final-normalizer-to-the-scoring-frame
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-tape-the-flat-sampler-prefix-keeps-the-tape-until-commit
        (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
        (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                 (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
  :in-theory (union-theories '(ts-tailframe-shift-ticks ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0 natp
      (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-an-accepted-step-keeps-the-original-tape-through-the-last-precommit-clock
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start))
    (ts-tape-active-window-p (1- end) pins start)))
 :hints (("Goal" :use (
     ts-tape-the-accepted-sampler-interval-is-an-active-history
     (:instance ts-tape-accepted-pre-scoring-interval-is-an-active-history
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-lpos-the-accepted-request-length-and-clock-cuts
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-tape-request-commit-cuts-to-its-last-unchanged-tape-clock (limit (ts-lpos-request-limit regs)))
     (:instance ts-tape-active-ticked-intervals-join-on-the-original-trace (k 0) (a (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (b 265281) (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     (:instance ts-tape-indexed-and-list-active-histories-agree (n (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))))
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
  :in-theory (union-theories '(ts-tailframe-zero acl2::commutativity-of-+ acl2::associativity-of-+
      acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0 natp (:type-prescription ts-tape-active-history-p)
      (:type-prescription ts-tape-active-window-p) (:e natp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-tape-the-fresh-sampled-token-fits-the-fitted-tape-word
 (unsigned-byte-p 9 (car (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape words)))
 :hints (("Goal" :use (ts-lpos-the-terminal-executable-score-vector-matches-fresh-sampling
      (:instance ts-cdf-full-prefix-choice-is-the-reference-sampled-token
          (pos (1- (len tape))) (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
      (:instance ts-cdf-prefix-choice-fits-the-register (rows 512)
          (scores (ts-head-maximum-reference-score-vector (1- (len tape)) (ts-lpos-model-prefix (len tape) 0 nil tape) tape))
          (target (ts-cdf-model-target (ts-head-maximum-reference-score-vector (1- (len tape)) (ts-lpos-model-prefix (len tape) 0 nil tape) tape)
                     words))))
    :in-theory (union-theories '(ts-mass-scan-table-is-the-fixed-reference-exponential (:e natp) (:e <) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defun ts-tape-launch-guard ()
 (svex-call '=== (list (ts-launch-step-form) -1)))
(defun ts-tape-launch-check-no-write ()
 (ts-qd-selected (m5d-vg-test '=== (ts-launch-step-form) -1) (ts-lpos-tape-write-contact)))
(ts-factor-compare (ts-tape-launch-check-no-write) (ts-tape-readonly-zero)
                   ts-tape-an-accepted-fitted-edge-keeps-the-tape-write-low)
(defun ts-tape-launch-length (next)
 (ts-qd-selected (m5d-vg-all (list (ts-tape-launch-guard)
                 (ts-head-clock-sized 8 (ts-launch-word 8 "length" nil)))) (ts-launch-word 8 "length" next)))
(ts-factor-compare (ts-tape-launch-length t) (ts-tape-launch-length nil)
                   ts-tape-a-fitted-launch-keeps-the-length)


(local (defthmd ts-tape-an-accepted-step-supplies-the-qualified-fitted-start
 (let* ((env (ts-row-edge-env rst rx prior)) (p (list rst rx)))
  (implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
   (and (ts-qn-bits-p p) (equal (svex-eval (ts-launch-step-form) env) -1)
        (equal (svex-eval (ts-launch-word 8 "length" nil) env) (nth 5 regs)))))
 :hints (("Goal" :use (
    (:instance ts-link-software-step-matches-the-fitted-wire-and-next-state (pins (list (list rst rx))))
    (:instance ts-link-core-and-registers-satisfy-the-clock-hypotheses (pins (list (list rst rx))))
    ts-launch-reference-receiver-and-parser-decide-when-to-start
    (:instance ts-launch-typed-packet-supplies-the-decoder-and-tape-length (env (ts-row-edge-env rst rx prior)))
    (:instance ts-launch-the-executable-packet-test-describes-the-fitted-start-condition (env (ts-row-edge-env rst rx prior)))
    (:instance ts-launch-tape-length-is-the-independent-parsers-sixth-register (env (ts-row-edge-env rst rx prior)))
    (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length")) (env (ts-row-edge-env rst rx prior))))
   :expand ((ts-link-core-history-p (list (list rst rx)) prior))
   :in-theory (union-theories '(ts-run-accepted-step-p ts-launch-agreement ts-link-agreement-p ts-qn-bits-p
       ts-launch-word member-equal car-cons cdr-cons endp (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-the-accepted-launch-preserves-the-initial-tape-and-length
 (let* ((start (ts-lpos-launched-state rst rx prior)) (length (len tape)))
 (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
      (unsigned-byte-p 8 length) (equal (nth 5 regs) length)
      (ts-lpos-tape-snapshot-p 0 (1- length) prior tape))
   (and (ts-lpos-tape-snapshot-p 0 (1- length) start tape)
        (equal (svex-eval (ts-launch-word 8 "length" nil) (ts-qn-env q start)) length))))
 :hints (("Goal" :use (
    ts-tape-an-accepted-step-supplies-the-qualified-fitted-start
    (:instance ts-tape-an-accepted-fitted-edge-keeps-the-tape-write-low (env (ts-row-edge-env rst rx prior)))
    (:instance ts-tape-a-fitted-launch-keeps-the-length (env (ts-row-edge-env rst rx prior)))
    (:instance ts-tape-no-fitted-write-retains-the-snapshot (pin (list rst rx)))
    (:instance ts-parser-a-register-value-is-carried-to-the-following-clock
       (field '(8 "length")) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-tape-launch-check-no-write ts-tape-launch-length ts-tape-launch-guard
        ts-tape-readonly-zero ts-lpos-launched-state ts-qn-env ts-qn-bits-p ts-launch-word ts-parser-register-fields
        m5d-vg-all ts-head-clock-eval-constant-test ts-kpage-known-equality ts-kpage-eval-bitand ts-kpage-select-true
        ts-product-clock-defined-size-makes-the-test-true ts-row-eval-of-integer
        member-equal endp car-cons cdr-cons (:e natp) (:e integerp) (:e endp) (:e consp) (:e member-equal) (:e 4vec-bitand) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-tape-accepted-window-bounds-the-last-tape-address-and-clock
 (let* ((limit (ts-lpos-request-limit regs)) (end (ts-lpos-request-commit-clock cached limit)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (posp end) (natp (1- end)) (unsigned-byte-p 8 (len tape))
         (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
         (equal (nth 5 regs) (len tape)))))
 :hints (("Goal" :use (ts-lpos-the-accepted-request-length-and-clock-cuts
      (:instance ts-tape-request-commit-cuts-to-its-last-unchanged-tape-clock (limit (ts-lpos-request-limit regs))))
   :in-theory (union-theories '(ts-lpos-request-entry-p unsigned-byte-p integer-range-p posp natp
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::fold-consts-in-+ fix-of-number
      (:type-prescription len) (:e equal) (:e expt)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-accepted-commit-edge-sees-the-full-original-tape
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)) (i (1- end)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start)
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
    (and (ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-mp-state-at i pins start) tape)
         (equal (svex-eval (ts-launch-word 8 "length" nil) (ts-mp-env-at i pins start)) (len tape))
         (ts-qn-bits-p (nth i pins)))))
 :hints (("Goal" :use (
     ts-tape-an-accepted-step-keeps-the-original-tape-through-the-last-precommit-clock
     (:instance ts-tape-accepted-window-bounds-the-last-tape-address-and-clock
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-tape-the-accepted-launch-preserves-the-initial-tape-and-length
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))) (q (nth 0 pins)))
     (:instance ts-tape-active-clocks-retain-both-the-original-tape-and-its-length
       (n (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))))
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :expand ((ts-nc-live-window-p (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)) pins
      (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (union-theories '(ts-mp-env-at ts-tailframe-zero zp posp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-length-of-an-appended-token
 (equal (len (append tape (list token))) (1+ (len tape)))
 :hints (("Goal" :induct (len tape) :in-theory (enable binary-append len)))))

(defthmd ts-tape-an-accepted-live-step-appends-exactly-the-freshly-sampled-token
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-lpos-request-commit-clock cached limit))
        (history (ts-lpos-request-serial-history serial-prefix rst rx cached limit pins))
        (words (ts-history-words-from-reset history reset))
        (sample (acl2::ts-fresh-sample (acl2::stories260k-fixed-rom) tape words))
        (new-tape (append tape (list (car sample)))) (out (ts-mp-state-at end pins start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start)
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
   (ts-lpos-tape-snapshot-p 0 (1- (len new-tape)) out new-tape)))
 :hints (("Goal" :use (
      ts-lpos-an-accepted-live-step-writes-the-same-token-and-generator-as-fresh-sampling
      ts-tape-the-accepted-commit-edge-sees-the-full-original-tape
      (:instance ts-tape-accepted-window-bounds-the-last-tape-address-and-clock
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-tape-the-fresh-sampled-token-fits-the-fitted-tape-word
        (words (ts-history-words-from-reset
          (ts-lpos-request-serial-history serial-prefix rst rx cached (ts-lpos-request-limit regs) pins)
          (ts-row-state-after powerup (list 0 first-rx)))))
      (:instance ts-tape-a-fitted-write-appends-the-observed-word-to-the-snapshot
        (pin (nth (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins))
        (prior (ts-mp-state-at (1- (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))) pins
           (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
   :expand ((ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)) pins
           (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (union-theories '(ts-mp-env-at ts-tape-the-length-of-an-appended-token
      car-cons cdr-cons zp posp acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      fix-of-number acl2::unicity-of-0 (:type-prescription len) (:e car) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
