; Recover the final normalization divisor at its observed accepted request edge.
(in-package "SV")
(include-book "fitted-trained-attention-value-and-feedforward-norm-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))

(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))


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

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-length-of-an-indexed-prefix
 (implies (natp n) (equal (len (ts-fb-ticks n k raw)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k raw)
   :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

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

(local (defthmd ts-issue-an-extra-modeled-clock-is-before-vocabulary-scoring
 (implies (ts-run-before-head-p s (append pins (list p)))
   (< (nth 2 (ts-deadline-model-end s pins)) 99))
 :hints (("Goal" :induct (ts-deadline-induct s pins)
    :in-theory (union-theories '((:induction ts-deadline-induct) ts-deadline-model-end
      ts-run-before-head-p binary-append endp car-cons cdr-cons (:e endp) (:e consp) (:e <) (:e equal))
      (theory 'minimal-theory))))))

(local (defthmd ts-issue-indexed-schedule-prefixes-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins))
          (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins)
           :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-issue-the-next-model-edge-splits-from-the-indexed-prefix
 (implies (natp n)
   (equal (append (ts-fb-ticks n 0 pins) (list (nth n pins)))
          (ts-fb-ticks (1+ n) 0 pins)))
 :hints (("Goal" :use ((:instance ts-issue-indexed-schedule-prefixes-join (a n) (b 1) (k 0)))
   :expand ((:free (k) (ts-fb-ticks 1 k pins)) (:free (k) (ts-fb-ticks 0 k pins)))
   :in-theory (union-theories '(natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-accepted-coordinate-at-zero-before-any-body-operands
 (let ((start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (equal (ts-body-state (ts-mp-env-at 0 pins start)) (ts-run-initial cached limit))
         (ts-body-canonical-active-p (ts-run-initial cached limit)))))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
      (:instance ts-run-decoded-step-establishes-the-model-coordinate (pins (list (nth 0 pins)))))
   :expand ((:free (st) (ts-mp-state-at 0 pins st)))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-launched-state
        ts-mp-env-at ts-body-current ts-qn-env car-cons cdr-cons (:e equal) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-every-elapsed-qualified-prefix-ends-at-a-canonical-pre-scoring-clock
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (s (ts-body-state (ts-mp-env-at n pins start))))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (< n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start) (ts-nc-live-window-p n pins start))
    (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))))
 :hints (("Goal" :cases ((equal n 0)) :use (
      ts-issue-accepted-coordinate-at-zero-before-any-body-operands
      ts-issue-the-fitted-coordinate-at-the-next-edge-follows-the-qualified-prefix
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
      (:instance ts-issue-the-reached-coordinate-identifies-the-elapsed-clocks-and-position-range
         (s (ts-run-initial cached (ts-lpos-request-limit regs))) (pins (ts-fb-ticks n 0 pins)))
      (:instance ts-issue-an-extra-modeled-clock-is-before-vocabulary-scoring
         (s (ts-run-initial cached (ts-lpos-request-limit regs))) (p (nth n pins)) (pins (ts-fb-ticks n 0 pins)))
      (:instance ts-issue-each-indexed-prefix-through-the-deadline-remains-pre-scoring
         (first cached) (limit (ts-lpos-request-limit regs)) (n (1+ n))))
   :in-theory (union-theories '(ts-issue-the-next-model-edge-splits-from-the-indexed-prefix
      ts-run-initial nth car-cons cdr-cons unsigned-byte-p integer-range-p natp posp
      (:e expt) (:e zp) (:e binary-+) (:e integerp) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-kfinal-a-position-clock-is-natural-for-every-causal-position
 (implies (unsigned-byte-p 7 limit)
   (natp (ts-lpos-end-clock limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp (:e expt) (:e <)) (theory 'minimal-theory))))))

(local (defthmd ts-kfinal-a-terminal-position-supplies-the-complete-cache-and-normalizer
 (let* ((out (ts-mp-state-at (ts-lpos-end-clock limit) pins prior))
        (after (ts-lpos-model-output limit ram tape)))
  (implies (and (unsigned-byte-p 7 limit) (ts-lpos-tape-p limit limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lpos-end-clock limit) pins prior))
    (and (ts-kframe-cache-prefix-agrees-p (1+ limit) 0 out after tape)
         (ts-ref-x-ram-agrees-p out after tape)
         (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 limit limit) (nth (ts-lpos-end-clock limit) pins) out))))
 :hints (("Goal" :use (
    (:instance ts-lpos-the-complete-position-delivers-the-executable-activation-and-advances-the-cache (pos limit))
    (:instance ts-lpos-five-completed-layers-supply-the-cache-prefix-of-the-next-position
          (pos limit) (prior (ts-mp-state-at (ts-lpos-end-clock limit) pins prior)) (ram (ts-lpos-model-output limit ram tape))))
  :in-theory (union-theories '(ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate member-equal endp car-cons cdr-cons
       unsigned-byte-p integer-range-p natp (:e expt) (:e endp) (:e consp) (:e <) (:e natp) (:e equal))
        (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-completed-final-position-supplies-the-reached-final-normalizer-operand
 (let* ((entry (ts-lpos-end-clock limit))
        (offset (+ 674 (* 152 row)))
        (env (ts-mp-env-at (+ entry offset) pins prior)))
   (implies (and (unsigned-byte-p 7 limit) (natp row) (< row 64)
                 (ts-lpos-tape-p limit limit pins prior ram tape)
                 (ts-nc-live-window-p (+ entry (1+ offset)) pins prior))
     (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-kfinal-a-position-clock-is-natural-for-every-causal-position
      ts-kfinal-a-terminal-position-supplies-the-complete-cache-and-normalizer
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (+ (ts-lpos-end-clock limit) 675 (* 152 row))) (i (ts-lpos-end-clock limit)))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (k (ts-lpos-end-clock limit)) (n (+ 675 (* 152 row))))
      (:instance ts-issue-the-final-physical-gain-reads-its-source-operands-from-a-reached-root
        (pos limit) (i (+ 18 (* 152 row))) (pins (nthcdr (ts-lpos-end-clock limit) pins))
        (prior (ts-mp-state-at (ts-lpos-end-clock limit) pins prior))
        (ram (ts-lpos-model-output limit ram tape)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (ts-lpos-end-clock limit)) (j (+ 674 (* 152 row)))))
   :in-theory (union-theories '(ts-lprob-suffix-first-pin natp acl2::fold-consts-in-+
      acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+
      (:e natp) (:e nfix) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
 (let ((k (ts-lpos-prefix-clock cached (- limit cached))))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
     (and (natp k) (natp (+ k 520)) (<= 520 (ts-lpos-end-clock limit)))))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-formula (pos cached) (n (- limit cached))))
   :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-final-normalizer-operands-at-an-explicit-elapsed-clock
 (let* ((start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (k (ts-lpos-prefix-clock cached (- limit cached)))
        (offset (+ (ts-lpos-end-clock limit) 674 (* 152 row)))
        (n (+ k offset)) (env (ts-mp-env-at n pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp row) (< row 64) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)
                (ts-nc-live-window-p (1+ n) pins start))
   (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix (limit (ts-lpos-request-limit regs)))
      (:instance ts-kfinal-a-position-clock-is-natural-for-every-causal-position (limit (ts-lpos-request-limit regs)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (1+ (+ (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached))
                   (ts-lpos-end-clock (ts-lpos-request-limit regs)) 674 (* 152 row))))
         (i (+ (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached)) 520))
         (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-issue-an-accepted-request-reaches-the-tape-entry-at-each-completed-position-prefix
         (pos (ts-lpos-request-limit regs))
         (n (+ (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached))
               (ts-lpos-end-clock (ts-lpos-request-limit regs)) 674 (* 152 row))))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
         (k (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached)))
         (n (+ (ts-lpos-end-clock (ts-lpos-request-limit regs)) 675 (* 152 row)))
         (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-issue-the-completed-final-position-supplies-the-reached-final-normalizer-operand
         (limit (ts-lpos-request-limit regs))
         (pins (nthcdr (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached)) pins))
         (prior (ts-mp-state-at (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached))
                      pins (ts-lpos-launched-state rst rx prior)))
         (ram (ts-lpos-model-prefix (- (ts-lpos-request-limit regs) cached) cached
                                     (ts-lpos-model-prefix cached 0 nil tape) tape)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
         (k (ts-lpos-prefix-clock cached (- (ts-lpos-request-limit regs) cached)))
         (j (+ (ts-lpos-end-clock (ts-lpos-request-limit regs)) 674 (* 152 row)))
         (prior (ts-lpos-launched-state rst rx prior))))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::commutativity-2-of-+
      acl2::associativity-of-+ acl2::fold-consts-in-+ (:e natp) (:e equal) (:e binary-+) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-accepted-request-establishes-the-final-normalizer-operand
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (env (ts-mp-env-at n pins start)) (s (ts-body-state env)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (posp n) (< n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)
                (ts-nc-live-window-p (1+ n) pins start)
                (equal (nth 2 s) 96) (equal (nth 3 s) 2))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
      ts-issue-the-next-fitted-variable-operand-is-at-its-certified-clock
      (:instance ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
         (s (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (1+ n)) (i n) (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-issue-the-final-normalizer-operands-at-an-explicit-elapsed-clock
         (row (nth 4 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))))
   :in-theory (union-theories '(ts-issue-variable-site-p ts-issue-site-geometry-p ts-issue-coordinate-clock member-equal
      natp posp unsigned-byte-p integer-range-p acl2::commutativity-of-+ acl2::commutativity-2-of-+
      acl2::associativity-of-+ acl2::fold-consts-in-+ (:e natp) (:e nfix) (:e expt) (:e equal) (:e binary-+) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
