; Establish the actual no-write clocks through the model, vocabulary, and sampler.
(in-package "SV")
(include-book "fitted-trained-active-tape-invariants" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defun ts-tape-active-count (n) (if (zp n) 0 (1+ (ts-tape-active-count (1- n))))))

(local (defthmd ts-tape-slot-environment-is-the-original-clock
 (equal (ts-head-arithmetic-slot-env i pins prior) (ts-mp-env-at i pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at ts-head-arithmetic-slot-env ts-qn-env
     ts-last-indexed-slot-state-is-the-original-clock-state) (theory 'minimal-theory))))))


(defun ts-tailbus-scoring-busy-form ()
 (svex-call '?* (list (svex-call '=== (list (ts-head-clock-control-word) 355)) (ts-control-core-busy-form) 0)))
(defun ts-tailbus-scoring-busy-reference ()
 (svex-call '?* (list (svex-call '=== (list (ts-head-clock-control-word) 355)) 1 0)))
(local (ts-launch-verify ts-tailbus-checked-busy-bit (ts-tailbus-scoring-busy-form) (ts-tailbus-scoring-busy-reference)))
(local (defthmd ts-tailbus-scoring-core-is-busy
 (implies (ts-head-clock-live-mac-p env) (equal (svex-eval (ts-control-core-busy-form) env) 1))
 :hints (("Goal" :use (ts-tailbus-checked-busy-bit)
   :in-theory (union-theories '(ts-tailbus-scoring-busy-form ts-tailbus-scoring-busy-reference ts-head-clock-live-mac-p
      ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-a-vocabulary-mac-edge-keeps-the-tape
 (let ((first (ts-head-arithmetic-slot-env 0 pins prior)) (env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (< n 262144) (< n (len pins)) (ts-head-clock-live-mac-p first)
     (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0)
     (equal (svex-eval (ts-control-phase-form) first) 0))
   (and (ts-qn-bits-p (nth n pins)) (ts-tape-defined-active-before-commit-p env))))
 :hints (("Goal" :use (ts-head-maximum-indexed-head-clock-is-live ts-head-maximum-sampler-is-idle-until-the-last-head-edge
     (:instance ts-tailbus-scoring-core-is-busy (env (ts-head-arithmetic-slot-env n pins prior)))
     (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes (env (ts-head-arithmetic-slot-env n pins prior))))
   :in-theory (union-theories '(ts-qn-bits-p (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tape-mass-scan-phase-is-positive-and-noncrossing
 (implies (and (natp n) (< n 2048))
  (and (unsigned-byte-p 4 (ts-mass-scan-phase-at n))
       (< 0 (ts-mass-scan-phase-at n))
       (not (equal (ts-mass-scan-phase-at n) 9))))
 :hints (("Goal" :use (ts-mass-scan-timeline-arithmetic)
   :in-theory (union-theories '(member-equal unsigned-byte-p integer-range-p natp
         car-cons cdr-cons endp (:e consp) (:e <) (:e equal) (:e expt)) (theory 'minimal-theory))
   :do-not-induct t))))

(defthmd ts-tape-a-mass-scan-edge-keeps-the-tape
 (let ((env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (< n 2048) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
    (and (ts-qn-bits-p (nth n pins)) (ts-tape-defined-active-before-commit-p env))))
 :hints (("Goal" :use (ts-tape-mass-scan-phase-is-positive-and-noncrossing ts-mass-scan-indexed-edge-has-live-pins
     ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
     (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes (env (ts-head-arithmetic-slot-env n pins prior))))
   :in-theory (union-theories '(ts-qn-bits-p ts-mass-scan-contacts-at (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defun ts-tape-active-history-p (history prior)
 (if (endp history) t
   (let ((pin (car history)))
    (and (ts-qn-bits-p pin)
         (ts-tape-defined-active-before-commit-p (ts-qn-env pin prior))
         (ts-tape-active-history-p (cdr history) (ts-row-state-after prior pin))))))

(defthmd ts-tape-each-of-the-two-draw-edges-keeps-the-tape
 (let* ((env (ts-row-edge-env rst rx prior))
        (second (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx)))))
 (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
      (ts-control-live-phase-p 5 t env) (equal (svex-eval (ts-control-cancel-form) second) 0)
      (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) env))
      (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) env)))
   (ts-tape-active-history-p (list (list rst rx) (list rotate-rst rotate-rx)) prior)))
 :hints (("Goal" :use (
   (:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
      (next-rst rotate-rst) (next-rx rotate-rx))
   (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes (env (ts-row-edge-env rst rx prior)))
   (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes
      (env (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))))
  :in-theory (union-theories '(ts-tape-active-history-p ts-control-live-phase-p ts-qn-env ts-qn-bits-p
       endp car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e <) (:e unsigned-byte-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tape-an-empty-history-is-active
 (implies (not (consp history)) (ts-tape-active-history-p history prior))
 :hints (("Goal" :in-theory (union-theories '(ts-tape-active-history-p endp) (theory 'minimal-theory))))))

(local (defthmd ts-tape-a-nonempty-product-tail-precedes-digit-63
 (implies (and (consp (cdr history)) (unsigned-byte-p 6 k) (equal (+ k (len history)) 64))
   (< k 63))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p len)))))

(defthmd ts-tape-the-scaled-draw-product-clocks-keep-the-tape
 (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
 (implies (and (equal (+ k (len history)) 64) (ts-product-clock-ready-p k total word work first)
               (ts-head-clock-uncanceled-window-p history prior pos))
    (ts-tape-active-history-p history prior)))
 :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
     :in-theory (union-theories '((:induction ts-product-clock-run-induction)
           endp len car-cons cdr-cons (:e consp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
     :do-not '(preprocess generalize eliminate-destructors))
   ("Subgoal *1/2" :cases ((consp (cdr history)))
    :use (ts-tape-a-nonempty-product-tail-precedes-digit-63
         (:instance ts-tape-an-empty-history-is-active
            (history (cdr history)) (prior (ts-row-state-after prior (car history))))
         ts-product-clock-live-window-supplies-pins-and-next-cancellation
         ts-product-clock-next-index-and-shift-remain-in-range
         (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
         (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                     (rst (caar history)) (rx (cadar history)) (next-rst (caadr history)) (next-rx (cadadr history)))
         (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes
                     (env (ts-row-edge-env (caar history) (cadar history) prior))))
    :expand ((ts-tape-active-history-p history prior))
    :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p ts-qn-env ts-qn-bits-p
        ts-product-clock-logtail-one-is-floor-half unsigned-byte-p integer-range-p posp natp zp endp len
        acl2::nfix-when-natp (:type-prescription len) acl2::fold-consts-in-+ commutativity-of-+
        associativity-of-+ fix-of-number unicity-of-0 car-cons cdr-cons
        (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal) (:e <) (:e binary-+) (:e expt))
        (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors))
  ("Subgoal *1/1" :expand ((ts-tape-active-history-p history prior))
     :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory)))))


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


(local (defthmd ts-tape-a-reached-pre-scoring-clock-keeps-the-tape
 (let ((env (ts-qn-env (car pins) prior)))
  (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) env) 0))
   (and (ts-qn-bits-p (car pins)) (ts-tape-defined-active-before-commit-p env))))
 :hints (("Goal" :use (
   (:instance ts-lpos-busy-is-the-first-model-coordinate (env (ts-qn-env (car pins) prior)))
   (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes (env (ts-qn-env (car pins) prior))))
  :expand ((ts-run-contacts-p pins prior))
  :in-theory (union-theories '(ts-body-current ts-qn-bits-p ts-qn-env
      endp (:e <) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-the-whole-qualified-program-prefix-keeps-the-tape
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0))
   (ts-tape-active-history-p pins prior))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
  :in-theory (union-theories '((:induction ts-run-induct) ts-run-before-head-p ts-run-contacts-p
      ts-tape-active-history-p endp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement ts-tailphase-one-reached-clock
      ts-tape-a-reached-pre-scoring-clock-keeps-the-tape)
  :expand ((ts-tape-active-history-p pins prior) (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
  :in-theory (union-theories '(ts-tailphase-first-pin endp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-tape-active-history-composes-over-adjacent-clocks
 (equal (ts-tape-active-history-p (append a b) prior)
    (and (ts-tape-active-history-p a prior) (ts-tape-active-history-p b (ts-row-replay a prior))))
 :hints (("Goal" :induct (ts-row-replay a prior)
  :in-theory (union-theories '((:induction ts-row-replay) ts-tape-active-history-p ts-row-replay
      binary-append endp car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd ts-tape-one-ticked-pin
 (equal (ts-fb-ticks 1 k pins) (list (nth k pins)))
 :hints (("Goal" :expand ((ts-fb-ticks 1 k pins))
   :in-theory (union-theories '(ts-fb-ticks (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-tape-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-tape-the-last-tick-splits-from-a-nonempty-prefix
 (implies (posp n)
   (equal (append (ts-fb-ticks (1- n) 0 pins) (list (nth (1- n) pins))) (ts-fb-ticks n 0 pins)))
 :hints (("Goal" :use ((:instance ts-tape-join-ticks (a (1- n)) (b 1) (k 0)))
   :in-theory (union-theories '(ts-tape-one-ticked-pin posp natp acl2::commutativity-of-+
      acl2::fold-consts-in-+ acl2::commutativity-2-of-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-indexed-and-list-active-histories-agree
 (implies (natp n)
  (equal (ts-tape-active-history-p (ts-fb-ticks n 0 pins) prior) (ts-tape-active-window-p n pins prior)))
 :hints (("Goal" :induct (ts-tape-active-count n)
  :in-theory (union-theories '((:induction ts-tape-active-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-tape-the-last-tick-splits-from-a-nonempty-prefix
    (:instance ts-tape-active-history-composes-over-adjacent-clocks
      (a (ts-fb-ticks (1- n) 0 pins)) (b (list (nth (1- n) pins))))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n (1- n)) (k 0)))
   :expand ((ts-tape-active-window-p n pins prior)
       (ts-mp-state-at 0 pins prior)
       (:free (st) (ts-tape-active-history-p (list (nth (1- n) pins)) st))
       (:free (st) (ts-tape-active-history-p nil st)))
   :in-theory (union-theories '(ts-mp-env-at natp posp zp acl2::unicity-of-0 fix-of-number
        car-cons cdr-cons endp (:type-prescription ts-tape-active-window-p) (:type-prescription ts-tape-active-history-p)
        (:e endp) (:e consp) (:e zp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-tape-active-window-p ts-fb-ticks
       ts-tape-active-history-p endp (:e endp) (:e zp)) (theory 'minimal-theory)))))


(defthmd ts-tape-all-vocabulary-mac-edges-keep-the-tape
 (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 262144) (<= n (len pins)) (ts-head-clock-live-mac-p first)
       (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0)
       (equal (svex-eval (ts-control-phase-form) first) 0))
   (ts-tape-active-window-p n pins prior)))
 :hints (("Goal" :induct (ts-tape-active-count n)
   :in-theory (union-theories '((:induction ts-tape-active-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-tape-a-vocabulary-mac-edge-keeps-the-tape (n (1- n))))
   :expand ((ts-tape-active-window-p n pins prior))
   :in-theory (union-theories '(natp zp posp ts-tape-slot-environment-is-the-original-clock)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-tape-active-window-p natp zp) (theory 'minimal-theory)))))

(defthmd ts-tape-all-mass-scan-edges-keep-the-tape
 (implies (and (natp n) (<= n 2048) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
   (ts-tape-active-window-p n pins prior))
 :hints (("Goal" :induct (ts-tape-active-count n)
   :in-theory (union-theories '((:induction ts-tape-active-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-tape-a-mass-scan-edge-keeps-the-tape (n (1- n))))
   :expand ((ts-tape-active-window-p n pins prior))
   :in-theory (union-theories '(natp zp posp ts-tape-slot-environment-is-the-original-clock)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-tape-active-window-p natp zp) (theory 'minimal-theory)))))
