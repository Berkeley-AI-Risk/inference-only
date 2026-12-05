; Derive the sampled core's numerical sources from each reached arithmetic stage and its live prefix.
(in-package "SV")
(include-book "fitted-trained-accepted-through-commit-wire" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))


(fgl::def-fgl-thm ts-issue-the-pre-scoring-decoder-identifies-the-two-exponential-sites
 (let ((pc (loghead 8 pc)) (pos (loghead 7 pos)))
  (implies (< pc 99)
   (iff (equal (car (s14-progress-decode pc pos)) 2) (member-equal pc '(48 76)))))
 :rule-classes nil)

(local (defthmd ts-issue-the-exponential-sites-are-exact-with-typed-counters
 (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos) (< pc 99))
   (iff (equal (car (s14-progress-decode pc pos)) 2) (member-equal pc '(48 76))))
 :hints (("Goal" :use (ts-issue-the-pre-scoring-decoder-identifies-the-two-exponential-sites)
    :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-current-registers-are-the-program-coordinates
 (let ((s (ts-body-state env)))
  (and (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
       (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
    (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-issue-ordinary-pre-scoring-clocks-need-no-numerical-source-hypotheses
 (let* ((s (ts-body-state env)) (pc (nth 2 s)) (age (nth 3 s)))
  (implies (and (ts-body-canonical-active-p s) (< pc 99)
       (not (and (equal age 1) (member-equal pc '(48 76))))
       (not (and (equal age 2) (member-equal pc '(8 52 65 82 96)))))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
     ts-issue-current-registers-are-the-program-coordinates ts-engine-op-is-the-program-opcode
     (:instance ts-issue-the-exponential-sites-are-exact-with-typed-counters
       (pc (nth 2 (ts-body-state env))) (pos (nth 8 (ts-body-state env))))
     (:instance ts-run-source-domain-implies-the-physical-counter-widths
       (pc (nth 2 (ts-body-state env))) (age (nth 3 (ts-body-state env))) (i (nth 4 (ts-body-state env)))
       (j (nth 5 (ts-body-state env))) (k (nth 6 (ts-body-state env))) (ell (nth 7 (ts-body-state env)))
       (pos (nth 8 (ts-body-state env))) (limit (nth 9 (ts-body-state env)))))
   :in-theory (union-theories '(ts-body-canonical-active-p ts-engine-op ts-exp-source-ready-p ts-exp-numeric-issue-p
       ts-div-source-ready-p ts-div-source-case member-equal car-cons cdr-cons endp
       (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-midlive-conditions-by-age
 (let ((i (loghead 8 i)) (b (if attention 6 63)) (row (loghead 6 row)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (and (< i 152) (ts-midclock-domain b row ell pos limit))
    (ts-midlive-model-conditions b i row ell pos limit))) :rule-classes nil))
(local (defthmd ts-midlive-conditions
 (implies (and (ts-midslot-valid-p i) (ts-midclock-domain base row ell pos limit)) (ts-midlive-model-conditions base i row ell pos limit))
 :hints (("Goal" :use ((:instance ts-midlive-conditions-by-age (attention (equal base 6))))
   :in-theory (union-theories '(ts-midslot-valid-p ts-midclock-domain member-equal acl2::loghead-identity car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-midlive-source-ready
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
       (ts-midslot-aligned-p base i row ell pos limit env) (implies (equal i 18) (ts-midlive-positive-den-p env)))
   (ts-div-source-ready-p env))
 :hints (("Goal" :use (ts-midlive-conditions ts-midlive-cursor-fields)
    :in-theory (union-theories '(ts-midslot-aligned-p ts-midlive-model-conditions ts-div-source-ready-p ts-midlive-positive-den-p (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-physical-den
 (equal (ts-rad-value pin prior)
        (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "den_q")) prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-value ts-mp-den ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-den-state
 (equal (ts-rad-value p prior) (ts-ret-den-value prior))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-den-value ts-midlive-physical-den) (theory 'minimal-theory))))))
(local (defthmd ts-midlive-entry-den
 (equal (svex-eval (ts-mp-den t nil) (ts-mp-env-at 0 pins prior)) (ts-ret-den-value prior))
 :hints (("Goal" :use ((:instance ts-midlive-den-state (p (nth 0 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-rad-value (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-midlive-initial-eighteen-clocks-supply-the-positive-divisor
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (ts-midseq-prefix-p 18 base pins prior))
   (ts-midlive-positive-den-p (ts-mp-env-at 18 pins prior)))
 :hints (("Goal" :use (ts-midlive-entry-den ts-midseq-the-physical-divide-issues-the-preceding-denominator-register
   (:instance ts-midseq-the-denominator-at-row-entry-is-retained-through-both-normalization-multiplications (n 16))
   (:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p (nth 0 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-midlive-entry-p ts-ff-frame-aux-p ts-midseq-row-prefix-p ts-midlive-positive-den-p
      ts-midlive-entry-den ts-mp-env-at ts-midlive-den-state ts-rad-value posp (:e natp) (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-a-live-normalizer-gain-row-does-not-issue-exponentials
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
     (ts-midslot-aligned-p base i row ell pos limit env)
     (equal (svex-eval (ts-control-cancel-form) env) 0))
   (ts-exp-source-ready-p env))
 :hints (("Goal" :use (ts-midlive-conditions ts-midlive-cursor-fields
     ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor ts-engine-op-is-the-program-opcode)
   :in-theory (union-theories '(ts-midlive-model-conditions ts-midslot-aligned-p ts-exp-source-ready-p
      ts-exp-numeric-issue-p ts-engine-op (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-each-reached-normalization-gain-clock-has-the-required-source-operands
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (natp i) (< i 152) (ts-midclock-domain base row ell pos limit)
      (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (1+ i)))
    (:instance ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule (n i))
    (:instance ts-midlive-source-ready (env (ts-mp-env-at i pins prior)))
    (:instance ts-issue-a-live-normalizer-gain-row-does-not-issue-exponentials (env (ts-mp-env-at i pins prior)))
    ts-midlive-initial-eighteen-clocks-supply-the-positive-divisor
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 19) (i 18)))
  :expand ((ts-nc-live-window-p (1+ i) pins prior))
  :in-theory (union-theories '(ts-midlive-prefix ts-midslot-valid-p unsigned-byte-p integer-range-p natp posp zp min (:e expt)
       acl2::fold-consts-in-+ acl2::associativity-of-+ fix-of-number acl2::unicity-of-0
       (:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defun ts-midall-induct (n row pins prior)
 (if (zp n) (list row pins prior) (ts-midall-induct (1- n) (1+ row) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior)))))
(local (defthmd ts-midall-clock-count
 (implies (posp n)
  (and (natp (* 152 n)) (<= 152 (* 152 n)) (natp (1- n)) (natp (* 152 (1- n))) (equal (+ 152 (* 152 (1- n))) (* 152 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-midall-live-row
 (implies (and (posp n) (ts-nc-live-window-p (* 152 n) pins prior))
  (and (ts-nc-live-window-p 152 pins prior)
       (ts-nc-live-window-p (* 152 (1- n)) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midall-clock-count
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 152 n)) (i 152))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 152) (n (* 152 (1- n)))))
   :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-end-coordinate
 (implies (and (member-equal base '(6 63)) (unsigned-byte-p 6 row))
   (iff (ts-midslot-aligned-p base 152 row ell pos limit env) (ts-midall-at base (1+ row) ell pos limit env)))
 :hints (("Goal" :cases ((equal row 63))
    :in-theory (union-theories '(ts-midslot-aligned-p ts-midall-at ts-midslot-coordinate ts-midclock-coordinate
       (:e ts-midslot-phase) (:e ts-midslot-age) (:e ts-midclock-length) ts-matrix-aligned-p ts-matrix-coordinate unsigned-byte-p integer-range-p
       acl2::unicity-of-0 fix commutativity-of-+ member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e acl2-numberp) (:e natp) (:e <) (:e integerp) (:e binary-+) (:e equal) (:e expt)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-legal-entry
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior))
   (ts-midlive-entry-p base row ell pos limit pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-midall-entry-p ts-midlive-entry-p ts-midslot-entry-p ts-midkeep-inputs-p ts-midall-at ts-midclock-domain unsigned-byte-p
       integer-range-p (:e expt) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-new-row
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior)
       (ts-nc-live-window-p 152 pins prior))
   (and (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior)
     (ts-midall-entry-p base (1+ row) ell pos limit ram tape (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midall-legal-entry
    ts-midlive-the-live-row-establishes-all-the-controls-and-retains-the-next-entry-registers
    (:instance ts-midlive-a-single-live-row-starting-on-its-original-inputs-writes-the-trained-value-without-assuming-engine-contacts (probe 0))
    (:instance ts-midall-end-coordinate (env (ts-mp-env-at 152 pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0) (k 152)))
   :in-theory (union-theories '(ts-midall-entry-p ts-midclock-domain ts-midkeep-inputs-p (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midall-index
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
   (and (unsigned-byte-p 6 row) (natp (1+ row)) (natp (1- n)) (equal (+ (1+ row) (1- n)) (+ row n)) (<= (+ (1+ row) (1- n)) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(local (defthmd ts-issue-the-counted-gain-row-has-a-reached-original-entry
 (implies (and (natp row) (natp n) (<= (+ row n) 64)
         (ts-midall-entry-p base row ell pos limit ram tape pins prior)
         (ts-nc-live-window-p (* 152 n) pins prior))
   (ts-midall-entry-p base (+ row n) ell pos limit ram tape (nthcdr (* 152 n) pins) (ts-mp-state-at (* 152 n) pins prior)))
 :hints (("Goal" :induct (ts-midall-induct n row pins prior)
    :in-theory (union-theories '((:induction ts-midall-induct) posp natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midall-index ts-midall-clock-count ts-midall-live-row ts-midall-new-row
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 152) (j (* 152 (1- n))))
       (:instance acl2::nthcdr-of-nthcdr (acl2::a (* 152 (1- n))) (acl2::b 152) (x pins)))
    :in-theory (union-theories '(posp natp zp acl2::nfix-when-natp acl2::commutativity-of-+ acl2::associativity-of-+
       acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e nfix) (:e natp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp acl2::nthcdr-when-zp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number
         (:e binary-*) (:e zp) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-issue-the-physical-gain-sweep-derives-source-contacts-from-its-first-row
 (let ((start (* 152 n)))
  (implies (and (natp row) (natp n) (< (+ row n) 64) (natp i) (< i 152)
         (ts-midall-entry-p base row ell pos limit ram tape pins prior)
         (ts-nc-live-window-p (+ start (1+ i)) pins prior))
    (and (ts-exp-source-ready-p (ts-mp-env-at (+ start i) pins prior))
         (ts-div-source-ready-p (ts-mp-env-at (+ start i) pins prior)))))
 :hints (("Goal" :use (
     ts-issue-the-counted-gain-row-has-a-reached-original-entry
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ (* 152 n) (1+ i))) (i (* 152 n)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (* 152 n)) (n (1+ i)))
     (:instance ts-midall-legal-entry (row (+ row n)) (pins (nthcdr (* 152 n) pins)) (prior (ts-mp-state-at (* 152 n) pins prior)))
     (:instance ts-issue-each-reached-normalization-gain-clock-has-the-required-source-operands
          (row (+ row n)) (pins (nthcdr (* 152 n) pins)) (prior (ts-mp-state-at (* 152 n) pins prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j i) (k (* 152 n))))
   :in-theory (union-theories '(ts-midall-entry-p ts-midclock-domain unsigned-byte-p integer-range-p natp
      (:e expt) (:e natp) (:e equal) (:e binary-*) acl2::commutativity-of-+ acl2::associativity-of-+
      acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-tailgain-four-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-tailgain-entry-ready
 (let* ((env (ts-qn-env p prior)) (s (ts-tailgain-coordinate i pos)) (pc (nth 2 s)) (age (nth 3 s)))
  (implies (and (ts-tailgain-layout i pos) (ts-tailgain-state-p s p prior) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-engine-ready-p env) (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env)
      (ts-factor-clock-p pc age env) (ts-div-source-ready-p env)
      (equal (svex-eval (ts-launch-observe :pc) env) pc) (unsigned-byte-p 8 pc) (< pc 99)
      (not (member-equal pc *ts-ret-den-writers*)))))
 :hints (("Goal" :use ((:instance ts-tailgain-four-fields (env (ts-qn-env p prior)))
     (:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env p prior)))
     (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil) (env (ts-qn-env p prior)))
     (:instance ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks (env (ts-qn-env p prior)))
     (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-tailgain-layout ts-tailgain-state-p ts-midexp-cursor ts-tailgain-prefetched-p ts-rad-value ts-factor-clock-p
     ts-div-source-ready-p ts-iter-extra-contacts-p ts-div-safe-flags-p ts-div-flag ts-engine-core-bit ts-engine-op posp
     member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))



(local (defun ts-issue-final-gain-count (n) (if (zp n) 0 (1+ (ts-issue-final-gain-count (1- n))))))

(local (defthmd ts-issue-final-gain-state-at-every-reached-clock
 (implies (and (natp n) (<= n 9728) (unsigned-byte-p 7 pos)
        (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 0 pins) prior)
        (ts-nc-live-window-p n pins prior))
  (ts-tailgain-state-p (ts-tailgain-coordinate n pos) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-issue-final-gain-count n)
    :in-theory (union-theories '((:induction ts-issue-final-gain-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (
       (:instance ts-tailgain-one-final-gain-clock-advances-the-controller-and-arithmetic-engines
         (i (1- n)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-nc-live-window-p n pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-mp-env-at natp posp zp acl2::commutativity-of-+ acl2::associativity-of-+
      acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at n pins prior) (ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-issue-final-gain-has-no-exponential-operand
 (implies (and (ts-tailgain-layout i pos) (ts-tailgain-state-p (ts-tailgain-coordinate i pos) p prior)
    (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (ts-exp-source-ready-p (ts-qn-env p prior)))
 :hints (("Goal" :use ((:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env p prior)))
     (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-tailgain-layout ts-tailgain-state-p ts-exp-source-ready-p ts-exp-numeric-issue-p
      ts-midexp-cursor ts-engine-op) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-each-reached-final-gain-clock-derives-the-required-source-operands
 (let* ((env (ts-mp-env-at i pins prior)) (limit 9728))
  (implies (and (natp i) (< i limit) (unsigned-byte-p 7 pos)
       (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 0 pins) prior)
       (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
     ts-tailgain-all-9728-final-gain-instruction-coordinates-use-the-fitted-controller
     (:instance ts-issue-final-gain-state-at-every-reached-clock (n i))
     (:instance ts-tailgain-entry-ready (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
     (:instance ts-issue-final-gain-has-no-exponential-operand (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at natp posp zp acl2::fold-consts-in-+
       acl2::associativity-of-+ acl2::unicity-of-0 fix-of-number) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-issue-the-original-rms-root-establishes-the-gain-entry
 (let ((after (ts-mp-state-at 656 pins prior)) (rest (nthcdr 656 pins)))
  (implies (and (ts-midrms-domain pc ell pos limit)
    (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior) (ts-nc-live-window-p 656 pins prior)
    (ts-ref-x-ram-agrees-p prior ram tape) (unsigned-byte-p 48 (ts-ff-frame-sum after))
    (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
   (ts-midall-entry-p (+ 4 pc) 0 ell pos limit ram tape rest after)))
 :hints (("Goal" :use (ts-midhist-the-contiguous-656-clock-prefix-delivers-the-original-trained-activation-vector-and-rms-divisor
     ts-midrms-the-square-sum-and-root-deliver-the-first-gain-entry-with-its-actual-engines-flags-and-lookup)
   :in-theory (union-theories '(ts-midall-entry-p ts-midrms-domain ts-midslot-entry-p ts-midall-at ts-ff-frame-aux-p ts-midclock-domain
       member-equal car-cons cdr-cons (:e unsigned-byte-p) (:e natp) (:e <) (:e consp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-fitted-rms-gain-reads-its-source-operands-from-a-reached-root
 (let ((base-index (+ 656 (* 152 n))))
  (implies (and (ts-midrms-domain pc ell pos limit)
       (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
       (ts-ref-x-ram-agrees-p prior ram tape) (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 656 pins prior)))
       (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))
       (natp n) (< n 64) (natp i) (< i 152) (ts-nc-live-window-p (+ base-index (1+ i)) pins prior))
    (and (ts-div-source-ready-p (ts-mp-env-at (+ base-index i) pins prior))
         (ts-exp-source-ready-p (ts-mp-env-at (+ base-index i) pins prior)))))
 :hints (("Goal" :use (ts-issue-the-original-rms-root-establishes-the-gain-entry
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 656 (* 152 n) (1+ i))) (i 656))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 656) (n (+ (* 152 n) (1+ i))))
   (:instance ts-issue-the-physical-gain-sweep-derives-source-contacts-from-its-first-row
     (base (+ 4 pc)) (row 0) (pins (nthcdr 656 pins)) (prior (ts-mp-state-at 656 pins prior)))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j (+ (* 152 n) i)) (k 656)))
  :in-theory (union-theories '(natp acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
    acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e natp) (:e binary-+) (:e binary-*) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-final-physical-gain-reads-its-source-operands-from-a-reached-root
 (implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728) (ts-nc-live-window-p (+ 657 i) pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior ram tape))
  (and (ts-div-source-ready-p (ts-mp-env-at (+ 656 i) pins prior))
       (ts-exp-source-ready-p (ts-mp-env-at (+ 656 i) pins prior))))
 :hints (("Goal" :use (ts-tailroot-the-656-clock-square-sum-and-root-supply-the-final-gain-entry
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 657 i)) (i 656))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 656) (n (1+ i)))
   (:instance ts-issue-each-reached-final-gain-clock-derives-the-required-source-operands
     (pins (nthcdr 656 pins)) (prior (ts-mp-state-at 656 pins prior)))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j i) (k 656)))
  :in-theory (union-theories '(natp acl2::nth-of-nthcdr acl2::nfix-when-natp
    acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
    acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-fo-first-nine
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (natp i) (< i 9))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior))
      (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row)))
 :hints (("Goal" :use ((:instance ts-fk-every-observed-clock-has-the-specified-program-counter-age-and-row (n 9)))
   :in-theory (union-theories '(ts-fk-two-inputs-p (:e <) (:e natp) (:e nfix)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-fo-count (n) (if (zp n) 0 (1+ (ts-fo-count (1- n))))))

(local (defthmd ts-fo-sum-latch-next
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
   (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at (1+ i) pins prior))
          (svex-eval (ts-rms-ss t t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))
      (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
     :expand ((ts-mp-state-at (1+ i) pins prior))
     :in-theory (e/d (ts-rms-ss ts-mp-env-at ts-factor-rising-env) (ts-qn-env ts-row-state-after nth ts-mp-state-at ts-launch-word svex-eval))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fo-same-sum-operand (equal (ts-exp-ss-source) (ts-rms-ss t nil))
 :hints (("Goal" :in-theory (enable ts-exp-ss-source ts-rms-ss)))))

(local (fgl::def-fgl-thm ts-fo-pc-set-checked
 (let ((k (loghead 8 i))) (implies (< k 192) (member-equal (ts-fk-pc k) '(75 76 77 78 79 80 81 82 83)))) :rule-classes nil))
(local (defthmd ts-fo-pc-in-the-set
 (implies (and (natp i) (< i 192)) (member-equal (ts-fk-pc i) '(75 76 77 78 79 80 81 82 83)))
 :hints (("Goal" :use (ts-fo-pc-set-checked (:instance acl2::loghead-identity (acl2::size 8) (acl2::i i)))
   :in-theory (e/d (natp unsigned-byte-p integer-range-p) (ts-fk-pc loghead member-equal)) :do-not-induct t))))
(local (defthmd ts-fo-one-sum-clock
 (let ((x (svex-eval (ts-rms-ss t nil) (ts-mp-env-at i pins prior))))
 (implies (and (natp i) (< i 192) (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior))
          (unsigned-byte-p 48 x)) (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at (1+ i) pins prior)) x)))
 :hints (("Goal" :use (ts-fo-pc-in-the-set ts-fo-sum-latch-next
     (:instance ts-fo-the-activation-instructions-preserve-the-sum-operand-latch (env (ts-mp-env-at i pins prior))))
   :in-theory (union-theories '(ts-factor-clock-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-fo-clocks-p (n pins prior)
 (if (zp n) t (let ((i (1- n))) (and (ts-qn-bits-p (nth i pins))
    (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior)) (ts-fo-clocks-p i pins prior))))))
(local (defthmd ts-fo-offset-arithmetic
 (implies (and (natp n) (not (zp n)) (<= n 192))
  (and (natp (1- n)) (< (1- n) 192) (<= (1- n) 192) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(local (defthmd ts-fo-no-sum-writes
 (let ((x (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior))))
  (implies (and (natp n) (<= n 192) (ts-fo-clocks-p n pins prior) (unsigned-byte-p 48 x))
     (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at n pins prior)) x)))
 :hints (("Goal" :induct (ts-fo-count n) :in-theory (union-theories '((:induction ts-fo-count) ts-fo-clocks-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-fo-one-sum-clock (i (1- n))) ts-fo-offset-arithmetic)
     :in-theory (union-theories '(ts-fo-clocks-p natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fo-first-nine-clocks
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (natp n) (<= n 9)) (ts-fo-clocks-p n pins prior))
 :hints (("Goal" :induct (ts-fo-count n) :in-theory (union-theories '((:induction ts-fo-count) ts-fo-clocks-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fo-first-nine (i (1- n))))
      :in-theory (e/d (ts-fo-clocks-p natp zp) (ts-fk-start-p ts-nc-live-window-p nth ts-factor-clock-p ts-qn-bits-p ts-fk-pc ts-fk-age ts-mp-env-at))
      :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-fk-count (n) (if (zp n) 0 (1+ (ts-fk-count (1- n))))))
(local (defthmd ts-fk-live-subprefix
 (implies (and (natp n) (natp i) (<= i n) (ts-nc-live-window-p n pins prior))
    (and (ts-nc-live-window-p i pins prior)
      (implies (< i n) (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))))
 :hints (("Goal" :induct (ts-fk-count n) :in-theory (e/d (ts-fk-count ts-nc-live-window-p natp zp)
      (ts-qn-bits-p ts-mp-env-at svex-eval nth ts-control-cancel-form)))
   ("Subgoal *1/2" :cases ((equal i n) (equal i (1- n)))))))
(local (defthmd ts-fk-two-input-subprefix
 (implies (and (natp n) (natp i) (<= i n) (ts-fk-two-inputs-p n pins prior)) (ts-fk-two-inputs-p i pins prior))
 :hints (("Goal" :in-theory (e/d (ts-fk-two-inputs-p natp) (ts-fk-source-p ts-mp-env-at))))))
(local (defthmd ts-fk-aligned-at-an-interior-edge
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (natp n) (<= n 192) (natp i) (< i n)
     (ts-fk-two-inputs-p n pins prior) (ts-nc-live-window-p n pins prior))
  (and (ts-fk-aligned-p i row ell pos limit (ts-mp-env-at i pins prior))
       (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :use (ts-fk-live-subprefix ts-fk-two-input-subprefix
          (:instance ts-fk-one-starting-coordinate-determines-every-clock-of-the-activation-row (n i)))
     :in-theory (union-theories '(ts-fk-start-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-swiglu-lookup-operands-are-ready-on-the-first-nine-clock-prefix
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior)
               (ts-nc-live-window-p 9 pins prior))
   (ts-fk-source-p 9 (ts-mp-env-at 9 pins prior)))
 :hints (("Goal" :use (ts-fo-the-exponential-input-is-the-gate-magnitude-from-the-starting-array
    (:instance ts-fo-first-nine-clocks (n 9)) (:instance ts-fo-no-sum-writes (n 9)))
   :in-theory (union-theories '(ts-fo-entry-p ts-fk-source-p ts-fo-same-sum-operand
      (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-swiglu-prefix-supplies-both-source-checks-as-they-are-used
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (natp n) (<= n 192)
       (ts-nc-live-window-p n pins prior))
   (ts-fk-two-inputs-p n pins prior))
 :hints (("Goal" :use (
   ts-issue-the-swiglu-lookup-operands-are-ready-on-the-first-nine-clock-prefix
   ts-fk-the-divider-receives-a-positive-divisor-before-the-controller-tests-it
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 9))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 58)))
   :in-theory (union-theories '(ts-fo-entry-p ts-fk-two-inputs-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-reached-swiglu-prefix-supplies-its-exponential-and-divider-operands
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (natp i) (< i 192)
        (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
   (:instance ts-issue-the-swiglu-prefix-supplies-both-source-checks-as-they-are-used (n (1+ i)))
   (:instance ts-fk-aligned-at-an-interior-edge (n (1+ i)))
   (:instance ts-fk-only-the-two-issue-clocks-need-arithmetic-contacts (env (ts-mp-env-at i pins prior))))
   :cases ((equal i 9) (equal i 58))
   :in-theory (union-theories '(ts-fo-entry-p ts-fk-start-p ts-fk-two-inputs-p ts-fk-source-p natp
      (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-vnc-model-bits
 (let ((age (loghead 7 a)) (row (loghead 6 r))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e)))
  (implies (ts-vnc-domain age row ell pos limit) (ts-vnc-model-p age row ell pos limit)))
 :rule-classes nil))
(local (defthmd ts-vnc-model
 (implies (ts-vnc-domain age row ell pos limit) (ts-vnc-model-p age row ell pos limit))
 :hints (("Goal" :use ((:instance ts-vnc-model-bits (a age) (r row) (l ell) (p pos) (e limit)))
 :in-theory (union-theories '(ts-vnc-domain ts-rwalk-domain acl2::loghead-identity (:e unsigned-byte-p) (:e equal))
   (theory 'minimal-theory))))))
(local (defthmd ts-vnc-fields
 (let ((s (ts-body-state env)))
  (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
       (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env))
       (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
       (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))
       (equal (nth 4 s) (svex-eval (ts-gain-row) env))
       (equal (nth 5 s) (svex-eval (ts-launch-observe :column) env))
       (equal (nth 6 s) (svex-eval (ts-launch-observe :inner) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr)
      (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-vnc-ready
 (implies (and (ts-vnc-domain age row ell pos limit)
          (equal (ts-body-state env) (ts-vnc-coordinate age row ell pos limit))
          (equal (svex-eval (ts-control-cancel-form) env) 0)
          (ts-div-safe-flags-p env) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env))
   (and (ts-engine-ready-p env) (ts-slow-input-ready-p nil env)
        (ts-body-running-defined-p env)
        (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env))))
 :hints (("Goal" :use (ts-vnc-model ts-vnc-fields ts-engine-op-is-the-program-opcode
     ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks
     ts-engine-ready-arithmetic-discharges-the-running-clock-condition
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil)))
   :in-theory (union-theories '(ts-vnc-model-p ts-midexp-cursor ts-vnc-coordinate ts-awalk-point ts-iter-extra-contacts-p
       ts-engine-op ts-exp-inputs-ready-p ts-exp-numeric-issue-p ts-div-source-ready-p ts-div-safe-flags-p ts-div-flag ts-engine-core-bit
       nth car-cons cdr-cons (:e car) (:e cdr) (:e zp) (:e binary-+) (:e consp) (:e endp) (:e ts-div-source-case)
       (:e equal) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnc-div-source-ready
 (implies (and (equal (ts-body-state env) (ts-vnc-coordinate age row ell pos limit))
          (implies (equal age 2) (and (unsigned-byte-p 40 (svex-eval (ts-vnd-denominator) env))
                                   (< 0 (svex-eval (ts-vnd-denominator) env)))))
   (ts-div-source-ready-p env))
 :hints (("Goal" :use (ts-vnc-fields)
  :in-theory (union-theories '(ts-vnc-coordinate ts-awalk-point ts-div-source-ready-p ts-vnd-denominator
     ts-hraw-q ts-ahead-width ts-div-source nth car-cons cdr-cons
     (:e ts-div-source-case) (:e car) (:e cdr) (:e zp) (:e binary-+) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnc-unsigned-widths
 (implies (and (ts-vnc-domain 0 row ell pos limit) (natp n) (< n 128))
  (and (ts-vnc-domain n row ell pos limit) (natp (1+ n))
       (equal (ts-vnc-at (1+ n) row ell pos limit) (ts-vnc-successor n row ell pos limit))))
 :hints (("Goal" :in-theory (enable ts-vnc-domain ts-vnc-at ts-vnc-successor unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vnc-first-states
 (and (equal (ts-mp-state-at 0 pins prior) prior)
      (equal (ts-mp-state-at 1 pins prior) (ts-row-state-after prior (nth 0 pins)))
      (equal (ts-mp-state-at 2 pins prior)
             (ts-row-state-after (ts-row-state-after prior (nth 0 pins)) (nth 1 pins))))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 2 pins prior))
          :in-theory (union-theories '((:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vnc-denominator-at-issue
 (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
               (ts-vnc-prefix-p 2 row ell pos limit pins prior))
   (and (unsigned-byte-p 40 (svex-eval (ts-vnd-denominator) (ts-mp-env-at 2 pins prior)))
        (< 0 (svex-eval (ts-vnd-denominator) (ts-mp-env-at 2 pins prior)))))
 :hints (("Goal" :use (
      (:instance ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head
        (pc 52) (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)))
      (:instance bitops::unsigned-byte-p-incr (acl2::a 38) (acl2::b 40) (acl2::x (ts-ahead-word :sum 40 (logtail 3 row) prior))))
  :in-theory (union-theories '(ts-vnc-row-entry-p ts-vnc-prefix-p ts-vnd-denominator ts-vnc-first-states
        ts-hraw-index ts-factor-rising-env ts-mp-env-at ts-qn-env posp (:e ts-hraw-bank) (:e ts-ahead-width)
        (:e natp) (:e zp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-issue-the-reached-attention-divider-prefix-supplies-the-positive-head-sum
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
         (natp i) (< i 128) (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
     (:instance ts-vnc-a-live-attention-row-and-its-original-head-sum-determine-all-divider-clocks (n i))
     (:instance ts-vnc-div-source-ready (age i) (env (ts-mp-env-at i pins prior)))
     (:instance ts-vnc-ready (age i) (env (ts-mp-env-at i pins prior)))
     (:instance ts-vnc-unsigned-widths (n i))
     (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
     ts-vnc-denominator-at-issue
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (1+ i)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 3) (i 2)))
   :cases ((equal i 2))
   :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (union-theories '(ts-vnc-prefix-p ts-vnc-at ts-vnc-row-entry-p ts-resreg-state-p ts-ff-frame-aux-p
     ts-exp-source-ready-p ts-mp-env-at natp zp posp acl2::fold-consts-in-+ acl2::associativity-of-+ fix-of-number acl2::unicity-of-0
     (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-elu-step-bits
 (let ((i (loghead 3 a)) (head (loghead 3 h)) (col (loghead 7 j))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e)))
   (implies (ts-cell-coordinates-p head col ell pos limit) (ts-elu-step-p i head col ell pos limit))) :rule-classes nil))
(local (defthmd ts-elu-step
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age))
   (ts-elu-step-p age head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-elu-step-bits (a age) (h head) (j col) (l ell) (p pos) (e limit)))
  :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-elu-fields
 (let ((s (ts-body-state env)))
 (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env)) (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env)) (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))
      (equal (nth 4 s) (svex-eval (ts-gain-row) env)) (equal (nth 8 s) (svex-eval (ts-launch-observe :position) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-elu-clock
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age) (ts-elu-live-p age head col ell pos limit pin prior)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p 48 age env) (ts-engine-active-p env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
        (ts-div-source-ready-p env) (iff (ts-exp-numeric-issue-p env) (equal age 1))
        (implies (equal age 7) (ts-aw-addr-p 48 head col 0 env)))))
 :hints (("Goal" :use (ts-elu-step (:instance ts-elu-fields (env (ts-qn-env pin prior)))
   (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env pin prior)))
   (:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env pin prior))))
   :in-theory (union-theories '(ts-cell-coordinates-p ts-elu-live-p ts-elu-step-p ts-elu-slot ts-eprob-point ts-awalk-point
    ts-body-state ts-factor-clock-p ts-qa-clock-p ts-aw-addr-p ts-aw-coord-p ts-ard-coordinates-p ts-div-source-ready-p
    ts-exp-numeric-issue-p ts-engine-op ts-gain-row unsigned-byte-p integer-range-p acl2::cons-equal car-cons cdr-cons
    member-equal (:e unsigned-byte-p) (:e expt) (:e ts-div-source-case) (:e ts-aw-slot) (:e ts-aw-site) (:e ts-ard-grid-p) (:e ts-ard-component-p)
    (:e natp) (:e <) (:e member-equal) (:e equal) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-elu-engine-checks
 (implies (and (ts-engine-active-p env) (ts-iter-agrees-p t env) (ts-iter-agrees-p nil env)
          (ts-div-safe-flags-p env) (ts-exp-matches-p env) (ts-div-source-ready-p env))
   (and (ts-body-running-defined-p env) (ts-slow-input-ready-p nil env)
        (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99)))
 :hints (("Goal" :use (ts-exp-the-scheduled-invariant-supplies-the-consumed-response ts-div-the-source-contacts-imply-the-retirement-condition
      ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks ts-engine-ready-arithmetic-discharges-the-running-clock-condition
      ts-engine-active-pc-is-defined (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-source-form
 (and (equal (ts-exp-ss-source) (ts-rms-ss t nil)) (equal (ts-fe-operand) (ts-div-source :a)))
 :hints (("Goal" :in-theory (enable ts-exp-ss-source ts-rms-ss ts-fe-operand ts-norm-a ts-div-source)))))
(local (defthmd ts-elu-flags-at
 (implies (ts-ff-frame-aux-p prior) (and (ts-div-safe-flags-p (ts-qn-env p prior)) (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) (ts-qn-env p prior)))))
 :hints (("Goal" :in-theory (union-theories '(ts-ff-frame-aux-p ts-fp-the-safe-flag-predicate-reads-only-prior-registers ts-elu-source-form ts-ff-frame-the-sum-operand-reads-only-the-starting-register) (theory 'minimal-theory))))))
(local (defthmd ts-elu-frame
 (implies (and (ts-qn-bits-p p) (ts-ff-frame-aux-p prior) (ts-factor-clock-p 48 age (ts-qn-env p prior))
    (ts-div-source-ready-p (ts-qn-env p prior)) (ts-slow-input-ready-p nil (ts-qn-env p prior)))
  (ts-ff-frame-aux-p (ts-row-state-after prior p)))
 :hints (("Goal" :use ((:instance ts-elu-flags-at)
    (:instance ts-kwalk-cache-and-attention-clocks-preserve-the-registered-sum)
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst nil) (next-rx nil))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p '(nil nil)) (prior (ts-row-state-after prior p))))
  :in-theory (union-theories '(ts-ff-frame-aux-p ts-factor-clock-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits
    (:e member-equal) (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-a-lookup-clock-advances
 (let ((env (ts-qn-env p prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-elu-live-p age head col ell pos limit p prior) (equal (svex-eval (ts-control-cancel-form) env) 0)
     (ts-exp-source-ready-p env))
  (ts-elu-live-p (1+ age) head col ell pos limit q (ts-row-state-after prior p))))
 :hints (("Goal" :use ((:instance ts-elu-clock (pin p)) ts-elu-step (:instance ts-elu-flags-at) ts-elu-frame
     (:instance ts-elu-engine-checks (env (ts-qn-env p prior)))
     (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-exp-one-fitted-clock-keeps-the-lookup-on-schedule (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-elu-live-p ts-elu-step-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-source-check
 (let ((env (ts-qn-env p prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age)
    (ts-elu-live-p age head col ell pos limit p prior) (equal (svex-eval (ts-control-cancel-form) env) 0)
    (implies (equal age 1) (unsigned-byte-p 64 (svex-eval (ts-fe-operand) env))))
 (and (ts-exp-source-ready-p env) (implies (equal age 1) (ts-fe-request-p 48 env)))))
 :hints (("Goal" :use ((:instance ts-elu-clock (pin p)) ts-elu-flags-at)
  :in-theory (union-theories '(ts-elu-live-p ts-exp-source-ready-p ts-fe-request-p ts-elu-source-form
    (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-elu-idle
 (iff (ts-dual-lut-idle env) (and (ts-exp-state-ready-p nil env) (equal (svex-eval (ts-exp-field "exp_valid" nil) env) 0)))
 :hints (("Goal" :in-theory (enable ts-dual-lut-idle ts-exp-state-ready-p bitp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-elu-ready-to-live
 (implies (ts-resreg-state-p (ts-eprob-point 48 0 head col ell pos limit) pin prior)
   (ts-elu-live-p 0 head col ell pos limit pin prior))
 :hints (("Goal" :use ((:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p pin)))
   :in-theory (union-theories '(ts-resreg-state-p ts-exp-matches-p ts-exp-cursor-at-p ts-elu-idle
    ts-elu-live-p ts-elu-slot ts-eprob-point ts-awalk-point nth car-cons cdr-cons (:e natp) (:e <) (:e zp) (:e binary-+)
    (:e bitp) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-pos
 (implies (and (posp n) (<= n 8)) (and (unsigned-byte-p 3 (1- n)) (natp (1- n)) (equal (1+ (1- n)) n) (<= (1- n) 8) (< (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-elu-step-state
 (implies (posp n) (equal (ts-mp-state-at n pins prior) (ts-row-state-after (ts-mp-state-at (1- n) pins prior) (nth (1- n) pins))))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-adjacent
 (implies (posp n)
 (equal (ts-factor-rising-env (nth (1- n) pins) (nth n pins) (ts-mp-state-at (1- n) pins prior)) (ts-mp-env-at n pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-elu-step-state ts-factor-rising-env ts-mp-env-at) (theory 'minimal-theory))))))
(local (defun ts-elu-count (n) (if (zp n) 0 (1+ (ts-elu-count (1- n))))))

(defun ts-issue-elu-entry-p (head col ell pos limit pins prior)
 (and (ts-cell-coordinates-p head col ell pos limit)
 (ts-resreg-state-p (ts-eprob-point 48 0 head col ell pos limit) (nth 0 pins) prior)
 (unsigned-byte-p 64 (svex-eval (ts-gap-a nil) (ts-mp-env-at 0 pins prior)))))
(local (defthmd ts-issue-elu-base
 (implies (ts-issue-elu-entry-p head col ell pos limit pins prior)
  (ts-elu-live-p 0 head col ell pos limit (nth 0 pins) (ts-mp-state-at 0 pins prior)))
 :hints (("Goal" :use ((:instance ts-elu-ready-to-live (pin (nth 0 pins))))
  :expand ((ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-issue-elu-entry-p (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-issue-elu-entry-read
 (implies (and (ts-issue-elu-entry-p head col ell pos limit pins prior) (ts-nc-live-window-p 1 pins prior))
 (and (equal (svex-eval (ts-fe-operand) (ts-mp-env-at 1 pins prior)) (svex-eval (ts-gap-a nil) (ts-mp-env-at 0 pins prior)))
      (unsigned-byte-p 64 (svex-eval (ts-fe-operand) (ts-mp-env-at 1 pins prior)))))
 :hints (("Goal" :use (ts-issue-elu-base (:instance ts-elu-adjacent (n 1))
  (:instance ts-elu-clock (age 0) (pin (nth 0 pins)) (prior (ts-mp-state-at 0 pins prior)))
  (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 1) (i 0))
  (:instance ts-elu-attention-lookup-loads-its-actual-operand-from-the-subtraction-register
   (p (nth 0 pins)) (q (nth 1 pins)) (prior (ts-mp-state-at 0 pins prior))))
 :in-theory (union-theories '(ts-issue-elu-entry-p ts-mp-env-at (:e unsigned-byte-p) (:e natp) (:e posp) (:e binary-+) (:e <) (:e equal))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-issue-elu-reached-state
 (implies (and (ts-issue-elu-entry-p head col ell pos limit pins prior) (natp n) (<= n 8) (ts-nc-live-window-p n pins prior))
   (ts-elu-live-p n head col ell pos limit (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-elu-count n) :in-theory (union-theories '((:induction ts-elu-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-elu-pos ts-elu-step-state ts-issue-elu-entry-read
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (1- n)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 1))
    (:instance ts-elu-source-check (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))
    (:instance ts-elu-a-lookup-clock-advances (age (1- n)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :cases ((equal (1- n) 1))
    :in-theory (union-theories '(ts-issue-elu-entry-p ts-mp-env-at natp zp posp (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use ts-issue-elu-base :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd ts-issue-the-reached-attention-exponential-prefix-supplies-its-source-words
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-issue-elu-entry-p head col ell pos limit pins prior)
        (unsigned-byte-p 3 i) (ts-nc-live-window-p (1+ i) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
     (:instance ts-issue-elu-reached-state (n i))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (1+ i)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (1+ i)) (i 1))
     ts-issue-elu-entry-read
     (:instance ts-elu-source-check (age i) (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
     (:instance ts-elu-clock (age i) (pin (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :cases ((equal i 1))
   :in-theory (union-theories '(ts-issue-elu-entry-p ts-mp-env-at unsigned-byte-p integer-range-p natp
     (:e expt) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
