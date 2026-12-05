; Follow an accepted request to the next fitted clock and the reached tape position.
(in-package "SV")
(include-book "fitted-trained-arithmetic-site-clocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))


(local (defthmd ts-issue-the-clock-budget-splits-at-a-plan-tail
 (implies (consp a)
  (equal (acl2::m5d-clock-budget (list (append a b) index age))
    (+ (acl2::m5d-clock-budget (list a index age)) (acl2::tp-plan-clocks b))))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-clock-budget acl2::m5d-plan-clocks-append binary-append
      acl2::associativity-of-+ acl2::commutativity-2-of-+ acl2::commutativity-of-+
      car-cons cdr-cons endp (:e consp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-issue-the-region-plan-provides-the-local-and-remaining-budget
 (let* ((region (acl2::m5d-region-blocks pc ell pos)) (plan (acl2::m5d-local-blocks pc region))
       (s (list 1 0 pc age i j k ell pos limit)))
  (implies (consp plan)
   (equal (ts-deadline-budget s) (+ (ts-issue-local-program-budget pc age i j k ell pos)
                         (acl2::tp-plan-clocks (acl2::m5d-after-region pc ell pos limit))))))
 :hints (("Goal" :use (
    (:instance ts-issue-the-clock-budget-splits-at-a-plan-tail
       (a (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))
       (b (acl2::m5d-after-region pc ell pos limit))
       (index (acl2::m5d-flat-index
        (nth 3 (acl2::m5d-layout pc)) (nth 2 (acl2::m5d-layout pc)) i j k
        (or (cadr (car (acl2::m5d-source-block pc ell pos))) 1)
        (or (caddr (car (acl2::m5d-source-block pc ell pos))) 1)))))
   :in-theory (union-theories '(ts-deadline-budget acl2::m5d-logical-cursor ts-issue-local-program-budget
      acl2::m5d-remaining-plan acl2::m5d-source-block nth car-cons cdr-cons endp
       (:e zp) (:e binary-+) (:e endp) (:e consp) (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-position-budget-is-its-clock-count-plus-the-future-plan
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit))
  (equal (ts-deadline-budget (ts-run-initial pos limit))
    (+ (ts-lpos-end-clock pos) (acl2::tp-plan-clocks (acl2::m5d-after-position pos limit)))))
 :hints (("Goal" :use ( (:instance ts-deadline-initial-budget (first pos))
      (:instance acl2::m5d-exact-clock-count-for-any-cached-start (acl2::pos (1+ pos)) (acl2::count (- limit pos)))
      (:instance acl2::m5d-head-clock-count (acl2::pos pos)))
   :cases ((equal pos limit))
   :in-theory (union-theories '(acl2::m5d-after-position ts-lpos-one-position-clock-is-linear-in-causal-length
       unsigned-byte-p integer-range-p natp posp (:e expt) (:e equal) (:e binary-+))
       (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-head-site-budget-gives-its-head-relative-clock
 (implies (and (natp pc) (<= 90 pc) (< pc 99)
               (unsigned-byte-p 7 pos)
               (consp (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos))))
   (equal (- (ts-deadline-budget (ts-run-initial pos pos))
             (ts-deadline-budget (list 1 0 pc age i j k ell pos pos)))
          (+ (ts-lpos-end-clock pos)
             (- 284832 (ts-issue-local-program-budget pc age i j k ell pos)))))
 :hints (("Goal" :use (
     (:instance ts-issue-the-position-budget-is-its-clock-count-plus-the-future-plan (limit pos))
     (:instance ts-issue-the-region-plan-provides-the-local-and-remaining-budget (limit pos))
     (:instance acl2::m5d-head-clock-count (acl2::pos pos)))
   :in-theory (union-theories '(acl2::m5d-after-region acl2::m5d-after-position
     (:e acl2::tp-plan-clocks) acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
     (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-prefix-clock-formula
 (implies (and (natp pos) (natp n))
  (equal (ts-lpos-prefix-clock pos n)
         (+ (* 2656040 n) (* 12160 pos n) (* 6080 n (1- n)))))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
          :in-theory (union-theories '((:induction ts-lpos-prefix-clock) natp zp (:e equal) (:e zp))
             (theory 'minimal-theory)))
         ("Subgoal *1/2" :expand ((ts-lpos-prefix-clock pos n))
          :use (ts-lpos-one-position-clock-is-linear-in-causal-length)
          :in-theory (union-theories '(natp zp (:e zp) (:e equal) (:e <)
              (:e integerp) (:e binary-+) (:e binary-*) acl2::|arith (* x (+ y z))|
              acl2::|arith (* c (* d x))|
              acl2::|arith (+ (* c x) (* d x))| acl2::|arith (+ c (+ d x))|
              acl2::|(arith-collect-+ y x)| acl2::arith-normalize-addends
              acl2::arith-bubble-down-+-bubble-down acl2::arith-bubble-down-+-match-1)
             (theory 'minimal-theory))
          :nonlinearp t :do-not '(preprocess) :do-not-induct t)
         ("Subgoal *1/1" :expand ((ts-lpos-prefix-clock pos n))
          :in-theory (enable natp zp)))))
 
(defthmd ts-issue-the-position-entries-are-separated-by-their-exact-prefix-clock
 (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 pos)
               (unsigned-byte-p 7 limit) (<= first pos) (<= pos limit))
   (equal (- (ts-deadline-budget (ts-run-initial first limit))
             (ts-deadline-budget (ts-run-initial pos limit)))
          (ts-lpos-prefix-clock first (- pos first))))
 :hints (("Goal" :use (ts-deadline-initial-budget
        (:instance ts-deadline-initial-budget (first pos))
        (:instance ts-lpos-prefix-clock-formula (pos first) (n (- pos first))))
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p (:e expt) (:e integerp) (:e equal))
      (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-issue-the-program-position-never-goes-backward
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i))
        (j (loghead 8 j)) (k (loghead 3 k)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit))
        (next (cadr (s14-progress-row s *m5d-vg-healthy-status*))))
   (implies (and (< pc 99) (s14-progress-domain s))
      (and (<= pos (nth 8 next)) (<= (nth 8 next) limit))))
 :counterexample-analysis-enabledp nil :rule-classes nil)

(defthmd ts-issue-the-program-clock-preserves-its-position-range
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
    (and (<= (nth 8 s) (nth 8 (ts-body-next-coordinate s)))
         (<= (nth 8 (ts-body-next-coordinate s)) (nth 9 s))))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget
       (:instance ts-run-source-domain-implies-the-physical-counter-widths
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
       (:instance ts-issue-the-program-position-never-goes-backward
             (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
   :expand ((ts-body-canonical-active-p s))
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))



(local (defthmd ts-issue-next-program-position-is-natural
 (implies (ts-body-canonical-active-p s) (natp (nth 8 s)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-canonical-active-p s14-progress-domain
       unsigned-byte-p integer-range-p natp nth car-cons cdr-cons (:executable-counterpart nth)
       (:executable-counterpart binary-+) (:executable-counterpart zp) (:executable-counterpart expt)
       (:executable-counterpart equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-issue-the-reached-coordinate-identifies-the-elapsed-clocks-and-position-range
 (implies (and (ts-body-canonical-active-p s) (ts-run-before-head-p s pins)
               (natp (nth 8 s)) (natp (nth 9 s)) (<= (nth 8 s) (nth 9 s)))
   (let ((end (ts-deadline-model-end s pins)))
     (and (ts-body-canonical-active-p end)
          (natp (nth 8 end))
          (natp (nth 9 end))
          (equal (+ (len pins) (ts-deadline-budget end)) (ts-deadline-budget s))
          (equal (nth 9 end) (nth 9 s))
          (<= (nth 8 s) (nth 8 end))
          (<= (nth 8 end) (nth 9 s)))))
 :hints (("Goal" :induct (ts-deadline-induct s pins)
    :in-theory (union-theories '((:induction ts-deadline-induct) ts-deadline-model-end ts-run-before-head-p
        len natp (:type-prescription ts-deadline-budget) (:type-prescription len) (:e len) endp (:e endp) (:e integerp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-run-domain-preserved-by-the-program
      ts-deadline-a-clock-consumes-one-unit ts-deadline-no-program-step-can-skip-vocabulary-entry
      ts-issue-the-program-clock-preserves-its-position-range
      (:instance ts-issue-next-program-position-is-natural (s (ts-body-next-coordinate s))))
    :expand ((ts-run-before-head-p s pins) (ts-deadline-model-end s pins) (len pins))
    :in-theory (union-theories '(len endp natp (:type-prescription ts-deadline-budget) (:type-prescription len) (:e zp) (:e len) (:e integerp) (:e <) (:e binary-+) (:e equal)
     acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-qualified-source-prefix-reaches-the-reference-coordinate
 (implies (and (equal s (ts-body-current pins prior))
               (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins)
               (ts-iter-engines-match-p pins prior)
               (ts-div-flags-at-p pins prior)
               (ts-exp-at-p pins prior)
               (ts-exp-contacts-p pins prior))
   (and (ts-run-contacts-p pins prior)
        (equal (ts-body-current nil (ts-deadline-state-after pins prior))
               (ts-deadline-model-end s pins))))
 :hints (("Goal" :use (ts-exp-the-issued-source-operands-suffice-through-the-pre-scoring-program
      ts-div-the-five-variable-sources-suffice-through-every-pre-scoring-clock
      ts-iter-fitted-engines-supply-every-handshake-through-the-program-prefix
      ts-run-bounded-coordinates-through-the-whole-model-prefix
      ts-deadline-final-physical-coordinate ts-deadline-final-program-coordinate)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-length-of-an-indexed-prefix
 (implies (natp n) (equal (len (ts-fb-ticks n k raw)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k raw)
   :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defthmd ts-lpos-the-trimmed-clock-history-starts-at-the-first-input
 (implies (posp n)
   (equal (car (ts-fb-ticks n 0 pins)) (nth 0 pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 pins))
  :in-theory (union-theories '(posp zp car-cons (:e zp) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-lpos-the-initial-safe-flags-are-visible-in-the-engine-contacts
 (implies (ts-fp-safe-p prior) (ts-div-flags-at-p pins prior))
 :hints (("Goal" :use ((:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (car pins))))
  :in-theory (union-theories '(ts-div-flags-at-p ts-qn-env) (theory 'minimal-theory))))))
(local (defthmd ts-lpos-the-initial-idle-lookup-is-visible-in-the-engine-contacts
 (implies (ts-dual-lut-ready-p prior) (ts-exp-initial-p pins prior))
 :hints (("Goal" :use ((:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p (car pins))))
   :in-theory (union-theories '(ts-exp-initial-p ts-exp-state-ready-p ts-dual-lut-idle ts-qn-env
      unsigned-byte-p integer-range-p bitp (:e expt) (:e <) (:e bitp) (:e equal) (:e integerp)) (theory 'minimal-theory))))))
(local (defthmd ts-issue-an-accepted-step-has-its-initial-engines-on-any-positive-prefix
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (history (ts-fb-ticks n 0 pins)))
  (implies (and (posp n) (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape))
   (and (ts-body-canonical-active-p (ts-run-initial cached limit))
        (equal (ts-body-current history start) (ts-run-initial cached limit))
        (ts-iter-engines-match-p history start)
        (ts-div-flags-at-p history start)
        (ts-exp-at-p history start))))
 :hints (("Goal" :use (
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
         (pins (ts-fb-ticks n 0 pins)))
    (:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step
         (pins (ts-fb-ticks n 0 pins)))
    (:instance ts-lpos-the-initial-safe-flags-are-visible-in-the-engine-contacts
         (pins (ts-fb-ticks n 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-lpos-the-initial-idle-lookup-is-visible-in-the-engine-contacts
         (pins (ts-fb-ticks n 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-exp-idle-response-at-step-establishes-the-lookup-invariant
         (pins (ts-fb-ticks n 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))))
  :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
       ts-lpos-launched-state ts-iter-initial-engines-p ts-lpos-the-trimmed-clock-history-starts-at-the-first-input posp
       bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp) (:e equal)
       car-cons cdr-cons (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-issue-each-indexed-prefix-through-the-deadline-remains-pre-scoring
 (let ((program (ts-run-initial first limit)))
   (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 limit) (<= first limit)
                 (natp n) (<= n (ts-lpos-request-before-scoring-clock first limit)))
      (ts-run-before-head-p program (ts-fb-ticks n 0 pins))))
 :hints (("Goal" :use (ts-run-initial-range-is-in-the-program-domain
      (:instance ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline (cached first))
      (:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-run-initial first limit)))
      (:instance ts-deadline-a-prefix-within-the-count-stays-in-the-body
                  (pins (ts-fb-ticks n 0 pins)) (s (ts-run-initial first limit)))
      ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock
      (:instance ts-issue-the-length-of-an-indexed-prefix (k 0) (raw pins)))
    :in-theory (union-theories '(ts-run-initial ts-deadline-from-range
           nth car-cons cdr-cons (:e zp) (:e <) (:e nfix) (:e equal) (:e binary-+))
           (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-an-accepted-step-reaches-the-exact-prefix-coordinate-from-earlier-operands
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (s (ts-run-initial cached limit))
        (history (ts-fb-ticks n 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (posp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p history start))
    (and (ts-run-before-head-p s history)
         (ts-run-contacts-p history start)
         (equal (ts-body-current nil (ts-deadline-state-after history start))
                (ts-deadline-model-end s history)))))
 :hints (("Goal" :use (
    ts-issue-an-accepted-step-has-its-initial-engines-on-any-positive-prefix
    ts-issue-the-request-entry-has-legal-start-and-limit
    (:instance ts-issue-each-indexed-prefix-through-the-deadline-remains-pre-scoring
                 (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-issue-the-qualified-source-prefix-reaches-the-reference-coordinate
         (pins (ts-fb-ticks n 0 pins)) (prior (ts-lpos-launched-state rst rx prior))
         (s (ts-run-initial cached (ts-lpos-request-limit regs)))))
  :in-theory (union-theories '(posp natp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-deadline-replay-is-the-fitted-replay
 (equal (ts-deadline-state-after history prior) (ts-row-replay history prior))
 :hints (("Goal" :induct (ts-row-replay history prior)
    :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-deadline-state-after endp)
       (theory 'minimal-theory))))))

(local (defthmd ts-issue-the-indexed-prefix-reaches-the-physical-state
 (implies (natp n)
   (equal (ts-deadline-state-after (ts-fb-ticks n 0 pins) prior) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
  :expand ((ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-issue-the-deadline-replay-is-the-fitted-replay acl2::unicity-of-0 fix-of-number
       acl2::fix natp (:e zp) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-indexed-cursor-is-independent-of-the-next-input
 (implies (and (posp n) (ts-qn-bits-p (nth (1- n) pins)))
   (equal (ts-body-state (ts-mp-env-at n pins prior))
          (ts-body-current nil (ts-mp-state-at n pins prior))))
 :hints (("Goal" :use ((:instance ts-run-after-state-is-independent-of-the-following-input-bits
    (rst (car (nth (1- n) pins))) (rx (cadr (nth (1- n) pins)))
    (next-rst (car (nth n pins))) (next-rx (cadr (nth n pins)))
    (prior (ts-mp-state-at (1- n) pins prior))))
  :expand ((ts-mp-state-at n pins prior))
  :in-theory (union-theories '(ts-mp-env-at ts-qn-env ts-qn-bits-p ts-body-current ts-head-clock-state-after-uses-the-two-pin-bits posp zp (:e car) (:e cdr)
       (:e bitp) (:e <) (:e zp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-fitted-coordinate-at-the-next-edge-follows-the-qualified-prefix
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (s (ts-run-initial cached limit))
        (history (ts-fb-ticks n 0 pins))
        (coord (ts-body-state (ts-mp-env-at n pins start))))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (posp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-nc-live-window-p n pins start)
                (ts-exp-contacts-p history start))
    (and (ts-run-before-head-p s history)
         (ts-run-contacts-p history start)
         (equal coord (ts-deadline-model-end s history)))))
 :hints (("Goal" :use (
     ts-issue-an-accepted-step-reaches-the-exact-prefix-coordinate-from-earlier-operands
     (:instance ts-issue-the-indexed-prefix-reaches-the-physical-state (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-issue-the-indexed-cursor-is-independent-of-the-next-input (prior (ts-lpos-launched-state rst rx prior))))
  :expand ((ts-nc-live-window-p n pins (ts-lpos-launched-state rst rx prior)))
  :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-tape-domain
 (implies (ts-lpos-tape-p pos limit pins prior ram tape)
  (and (unsigned-byte-p 7 pos) (natp pos) (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-tape-p ts-ed-entry-p natp acl2::unsigned-byte-p-forward)
     (theory 'minimal-theory))))))


(local (defthmd ts-issue-a-nonempty-position-prefix-takes-positive-clock-time
 (implies (and (natp start) (posp n))
   (posp (ts-lpos-prefix-clock start n)))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-formula (pos start)))
   :in-theory (union-theories '(natp posp 
      (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos-index-difference
 (implies (and (integerp start) (integerp limit))
  (equal (+ start (- limit start)) limit))
 :hints (("Goal" :in-theory (enable acl2::commutativity-2-of-+)))))

(local (defthmd ts-lpos-zero-difference
 (implies (integerp x) (equal (- x x) 0))
 :hints (("Goal" :in-theory (enable acl2::commutativity-2-of-+)))))



(defthmd ts-issue-the-tape-snapshot-supplies-each-reached-position
 (let* ((n (- pos start)) (k (ts-lpos-prefix-clock start n))
        (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins))
        (physical-prefix (ts-fb-ticks k 0 pins)))
  (implies (and (ts-lpos-tape-p start limit pins prior ram tape)
       (unsigned-byte-p 7 pos) (<= start pos) (<= pos limit)
       (ts-lpos-tape-snapshot-p start limit prior tape)
       (equal coord (ts-body-current physical-prefix prior)) (ts-body-canonical-active-p coord)
       (ts-run-before-head-p coord physical-prefix) (ts-run-contacts-p physical-prefix prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 pins) prior)) 0)
       (ts-nc-live-window-p (+ k 520) pins prior))
     (ts-lpos-tape-p pos limit tail st (ts-lpos-model-prefix n start ram tape) tape)))
 :hints (("Goal" :cases ((equal start pos))
  :use (
   (:instance ts-lpos-tape-domain (pos start))
   (:instance ts-lpos-prefix-clock-formula (pos start) (n (- pos start)))
   (:instance ts-issue-a-nonempty-position-prefix-takes-positive-clock-time (n (- pos start)))
   (:instance ts-lpos-the-actual-snapshot-stays-valid-through-the-pre-scoring-history
      (raw pins) (n (ts-lpos-prefix-clock start (- pos start))))
   (:instance ts-lpos-a-stable-tape-window-supplies-all-intake-words-at-their-actual-clocks (pos start) (n (- pos start)))
   (:instance ts-lpos-every-fitted-position-prefix-delivers-the-next-tape-entry-and-executable-cache
      (pos start) (n (- pos start))))
  :expand ((:free (pos) (ts-lpos-model-prefix 0 pos ram tape)) (ts-lpos-prefix-clock start 0)
     (ts-mp-state-at 0 pins prior) (nthcdr 0 pins))
  :in-theory (union-theories '(natp posp zp unsigned-byte-p integer-range-p (:e expt) ts-lpos-index-difference ts-lpos-zero-difference acl2::fold-consts-in-+ acl2::commutativity-of-+
     acl2::unicity-of-0 fix-of-number (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
