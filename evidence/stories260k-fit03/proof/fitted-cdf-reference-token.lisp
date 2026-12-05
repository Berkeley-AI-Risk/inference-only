(in-package "SV")
(include-book "fitted-cdf-reference-masses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/cdf"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "sampled-reference/sampled/sampler-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (deftheory ts-cdf-index-arithmetic
         (union-theories '(unsigned-byte-p integer-range-p natp zp fix-of-number unicity-of-0
                           acl2::fold-consts-in-+ associativity-of-+ commutativity-of-+
                           (:e consp) (:e equal) (:e integerp) (:e natp) (:e expt)
                           (:e <) (:e binary-+) (:e binary-*))
                         (theory 'minimal-theory))))

; The final product edge establishes the retained choice on the same pin history.

(defthmd ts-cdf-product-last-bit-initializes-choice-on-the-scan-history
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
    (implies (and (equal (+ k (len history)) 64)
                  (ts-product-clock-ready-p k total word work first)
                  (ts-head-clock-uncanceled-window-p history prior pos))
             (equal (svex-eval (ts-cdf-result-word) after) 0)))
  :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
           :in-theory (union-theories '((:induction ts-product-clock-run-induction) endp len
                                        car-cons cdr-cons (:e consp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr history)))
           :use (ts-product-clock-live-window-supplies-pins-and-next-cancellation
                 ts-product-clock-next-index-and-shift-remain-in-range
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
                 (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history)))
                 (:instance ts-cdf-product-initializes-the-retained-choice
                            (rst (caar history)) (rx (cadar history))))
           :expand ((len (cdr history)) (ts-row-replay history prior)
                    (ts-row-replay (cdr history) (ts-row-state-after prior (car history))))
           :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p
                                        ts-product-clock-logtail-one-is-floor-half
                                        unsigned-byte-p integer-range-p natp zp endp len
                                        acl2::nfix-when-natp (:type-prescription len)
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        fix-of-number unicity-of-0 car-cons cdr-cons
                                        (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal)
                                        (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(ts-product-clock-ready-p unsigned-byte-p integer-range-p
                                        len endp (:e integerp) (:e consp) (:e expt) (:e equal) (:e <)
                                        fix-of-number unicity-of-0) (theory 'minimal-theory)))))

; Lift the fitted READ and CROSS register transfers to indexed pin histories.

(defund ts-cdf-registers-match-p (prefix selected env)
  (and (equal (svex-eval (ts-product-clock-selection-prefix) env) prefix)
       (equal (svex-eval (ts-cdf-result-word) env) selected)))

(defthmd ts-cdf-indexed-read-preserves-the-two-registers
  (let ((before (ts-head-arithmetic-slot-env n pins prior)) (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (natp n) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
                  (equal (svex-eval (ts-control-phase-form) before) 8)
                  (equal (svex-eval (ts-control-core-busy-form) before) 0)
                  (ts-cdf-registers-match-p prefix selected before))
             (ts-cdf-registers-match-p prefix selected after)))
  :hints (("Goal" :use (ts-mass-scan-indexed-edge-has-live-pins ts-head-logit-slot-state-is-advanced-by-one-sample
                         (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins)) (prior
                           (ts-head-arithmetic-slot-state n pins prior)))
                         (:instance ts-cdf-live-read-retains-the-prefix-and-choice (rst (car (nth n pins))) (rx (cadr
                           (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-control-live-phase-p ts-cdf-registers-match-p)
             (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-indexed-cross-advances-the-two-registers
  (let ((before (ts-head-arithmetic-slot-env n pins prior)) (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (natp n) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
                  (equal (svex-eval (ts-control-phase-form) before) 9)
                  (equal (svex-eval (ts-control-core-busy-form) before) 0)
                  (equal (svex-eval (ts-score-path-read-word-form) before) mass)
                  (equal (svex-eval (ts-product-clock-target-word) before) target)
                  (equal (svex-eval (ts-sampler-current-row-form) before) row)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected) (unsigned-byte-p 40 prefix)
                  (unsigned-byte-p 40 target) (unsigned-byte-p 40 mass) (unsigned-byte-p 40 (+ prefix mass))
                  (ts-cdf-registers-match-p prefix selected before))
             (ts-cdf-registers-match-p (+ prefix mass) (if (acl2::ts-cdf-cross-p prefix mass target) row selected)
               after)))
  :hints (("Goal" :use (ts-mass-scan-indexed-edge-has-live-pins ts-head-logit-slot-state-is-advanced-by-one-sample
                         (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins)) (prior
                           (ts-head-arithmetic-slot-state n pins prior)))
                         (:instance ts-cdf-live-cross-updates-the-prefix-and-selected-registers (rst (car
                           (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-control-live-phase-p ts-cdf-registers-match-p)
             (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

; Accumulate reference choices in the order in which the circuit visits the rows.

(defun ts-cdf-prefix-choice (rows scores target)
  (if (zp rows) 0
    (let ((row (1- rows)))
      (if (acl2::ts-cdf-cross-p (ts-mass-scan-reference-prefix-total row scores) (acl2::ts-mass
        (acl2::ts-maximum scores) (nth row scores) (exp-words)) target)
          row (ts-cdf-prefix-choice row scores target)))))

(defthmd ts-cdf-prefix-choice-after-one-row
  (implies (natp row) (equal (ts-cdf-prefix-choice (1+ row) scores target) (if (acl2::ts-cdf-cross-p
    (ts-mass-scan-reference-prefix-total row scores) (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores)
      (exp-words)) target) row (ts-cdf-prefix-choice row scores target))))
  :hints (("Goal" :expand ((ts-cdf-prefix-choice (1+ row) scores target)) :in-theory
    (theory 'ts-cdf-index-arithmetic))))

(defthmd ts-cdf-prefix-choice-fits-the-register
  (implies (and (natp rows) (<= rows 512)) (unsigned-byte-p 9 (ts-cdf-prefix-choice rows scores target)))
  :hints (("Goal" :induct (ts-mass-scan-reference-prefix-total rows scores)
           :in-theory (union-theories '((:induction ts-mass-scan-reference-prefix-total))
             (theory 'ts-cdf-index-arithmetic))
           :expand ((ts-cdf-prefix-choice rows scores target)) :do-not '(preprocess generalize eliminate-destructors))))

(defthmd ts-cdf-one-reference-row-fits-the-physical-datapath
  (implies (unsigned-byte-p 9 row)
           (and (unsigned-byte-p 40 (ts-mass-scan-reference-prefix-total row scores)) (unsigned-byte-p 40
             (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) (exp-words)))
                (unsigned-byte-p 40 (+ (ts-mass-scan-reference-prefix-total row scores) (acl2::ts-mass
                  (acl2::ts-maximum scores) (nth row scores) (exp-words))))
                (unsigned-byte-p 9 (ts-cdf-prefix-choice row scores target))))
  :hints (("Goal" :use ((:instance ts-cdf-prefix-choice-fits-the-register (rows row))
                         ts-mass-scan-reference-prefix-total-step
                         (:instance ts-mass-scan-no-reference-prefix-overflows-the-total-register (rows row))
                         (:instance ts-mass-scan-no-reference-prefix-overflows-the-total-register (rows (1+ row)))
                         (:instance ts-mass-scan-fixed-exponential-mass-is-bounded (best (acl2::ts-maximum scores))
                           (score (nth row scores))))
           :in-theory (theory 'ts-cdf-index-arithmetic) :do-not '(preprocess) :do-not-induct t)))

; The fixed score vector gives a positive total and a representable target.

(defthmd ts-cdf-executable-logits-are-integers
  (integer-listp (acl2::ts-read-logits count ram rom tape))
  :hints (("Goal" :induct (acl2::ts-read-logits count ram rom tape)
           :expand ((acl2::ts-read-logits count ram rom tape))
           :in-theory (union-theories '((:induction acl2::ts-read-logits) (:type-prescription acl2::tp-read)
                                        integer-listp car-cons cdr-cons (:e integer-listp) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd ts-cdf-nonzero-length-implies-a-first-entry
  (implies (equal (len xs) 512) (consp xs))
  :hints (("Goal" :expand ((len xs)) :in-theory (theory 'minimal-theory) :do-not-induct t)))

(defthmd ts-cdf-reference-score-vector-has-512-integer-entries
  (and (integer-listp (ts-head-maximum-reference-score-vector pos ram tape)) (consp
    (ts-head-maximum-reference-score-vector pos ram tape)) (equal (len (ts-head-maximum-reference-score-vector pos ram
      tape)) 512))
  :hints (("Goal" :use (ts-head-maximum-reference-score-vector-length
                         (:instance ts-cdf-nonzero-length-implies-a-first-entry (xs
                           (ts-head-maximum-reference-score-vector pos ram tape))))
           :in-theory (union-theories '(ts-head-maximum-reference-score-vector ts-cdf-executable-logits-are-integers
                                        (:e consp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-rom-entry-for-a-maximal-score-is-one-in-q30
  (equal (car (exp-words)) 1073741824)
  :hints (("Goal" :in-theory (union-theories '((:e exp-words) (:e car) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-cdf-reference-target-is-representable-and-below-the-sum
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (total (acl2::ts-total (acl2::ts-masses scores
    (acl2::ts-maximum scores) (exp-words))))
         (target (acl2::ts-target word total)))
    (and (unsigned-byte-p 40 target) (< target total)))
  :hints (("Goal" :use (ts-cdf-reference-score-vector-has-512-integer-entries
                        ts-cdf-rom-entry-for-a-maximal-score-is-one-in-q30
                        ts-mass-scan-full-reference-prefix-total-is-the-sampler-total
                        ts-mass-scan-table-is-the-fixed-reference-exponential
                        (:instance ts-mass-scan-no-reference-prefix-overflows-the-total-register (rows 512) (scores
                          (ts-head-maximum-reference-score-vector pos ram tape)))
                        (:instance acl2::ts-nonempty-integer-scores-have-positive-sampling-mass
                                   (acl2::scores (ts-head-maximum-reference-score-vector pos ram tape)) (acl2::table
                                     (exp-words)))
                        (:instance acl2::ts-sampling-target-is-inside-total-mass
                                   (acl2::word word)
                                   (acl2::total (acl2::ts-total (acl2::ts-masses
                                     (ts-head-maximum-reference-score-vector pos ram tape) (acl2::ts-maximum
                                       (ts-head-maximum-reference-score-vector pos ram tape)) (exp-words))))))
           :in-theory (union-theories '(posp) (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the indexed prefix fold with the executable cumulative sampler.

(defthmd ts-cdf-scanning-one-more-mass-tests-the-next-interval
  (implies (and (natp prefix) (natp row) (natp mass))
           (equal (acl2::ts-scan-cdf (append left (list mass)) prefix target row selected)
                  (if (acl2::ts-cdf-cross-p (+ prefix (acl2::ts-total left)) mass target)
                      (+ row (len left))
                    (acl2::ts-scan-cdf left prefix target row selected))))
  :hints (("Goal" :induct (acl2::ts-scan-cdf left prefix target row selected)
           :expand ((:free (a b c d x y) (acl2::ts-scan-cdf (cons x y) a b c d)))
           :in-theory (union-theories '(acl2::ts-scan-cdf acl2::ts-total binary-append len endp nfix
                                        car-cons cdr-cons (:type-prescription nfix) (:type-prescription acl2::ts-total)
                                        (:type-prescription len) (:e endp) (:e car) (:e cdr))
                                          (theory 'ts-cdf-index-arithmetic))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-cdf-scanning-a-reference-prefix-extends-the-choice
  (let* ((masses (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words)))
         (prev (acl2::ts-scan-cdf (take row masses) 0 target 0 0)))
    (implies (and (natp row) (< row (len scores)))
             (equal (acl2::ts-scan-cdf (take (1+ row) masses) 0 target 0 0)
                    (if (acl2::ts-cdf-cross-p (ts-mass-scan-reference-prefix-total row scores) (acl2::ts-mass
                      (acl2::ts-maximum scores) (nth row scores) (exp-words)) target) row prev))))
  :hints (("Goal" :use ((:instance ts-cdf-scanning-one-more-mass-tests-the-next-interval
                                    (prefix 0) (row 0) (left (take row (acl2::ts-masses scores
                                      (acl2::ts-maximum scores) (exp-words))))
                                    (mass (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) (exp-words)))
                                      (selected 0))
                         (:instance ts-mass-scan-reference-prefix-total-is-the-specification-prefix-total (rows row))
                         (:instance ts-head-logit-take-successor-splits-off-one-sample (n row) (pins
                           (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words))))
                         (:instance ts-mass-scan-each-specification-mass-comes-from-its-indexed-score
                                    (i row) (table (exp-words)) (best (acl2::ts-maximum scores)))
                         (:instance ts-mass-scan-specification-masses-have-the-score-vector-length
                                    (table (exp-words)) (best (acl2::ts-maximum scores)))
                         (:instance ts-mass-scan-fixed-exponential-mass-is-bounded
                                    (best (acl2::ts-maximum scores)) (score (nth row scores))))
           :in-theory (union-theories '(acl2::len-of-take (:type-prescription acl2::ts-total) acl2::nfix-when-natp
                                        (:type-prescription len)) (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-prefix-choice-is-the-executable-cdf-scan
  (implies (and (natp rows) (<= rows (len scores)))
           (equal (ts-cdf-prefix-choice rows scores target)
                  (acl2::ts-scan-cdf (take rows (acl2::ts-masses scores (acl2::ts-maximum scores)
                    (exp-words))) 0 target 0 0)))
  :hints (("Goal" :induct (ts-mass-scan-reference-prefix-total rows scores)
           :in-theory (union-theories '((:induction ts-mass-scan-reference-prefix-total))
             (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ((:instance ts-cdf-prefix-choice-after-one-row (row (1- rows)))
                                (:instance ts-cdf-scanning-a-reference-prefix-extends-the-choice (row (1- rows))))
           :in-theory (theory 'ts-cdf-index-arithmetic))
          ("Subgoal *1/1" :expand ((ts-cdf-prefix-choice rows scores target))
           :in-theory (union-theories '(acl2::take-of-zero acl2::ts-scan-cdf (:e endp))
             (theory 'ts-cdf-index-arithmetic)))))

; Define the complete qualified history through head, mass, draw, product and CDF.

(defun ts-cdf-draw-entry (clears head-pins frame mass-pins)
  (ts-head-arithmetic-slot-state 2048 mass-pins
    (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))

(defun ts-cdf-product-entry (clears head-pins frame mass-pins rst rx rotate-rst rotate-rx)
  (ts-row-state-after (ts-row-state-after (ts-cdf-draw-entry clears head-pins frame mass-pins) (list rst rx))
                      (list rotate-rst rotate-rx)))

(defun ts-cdf-selection-entry (clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)
  (ts-row-replay product-pins (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx)))

(defun ts-cdf-generator-words (clears head-pins frame mass-pins rst rx)
  (let ((draw (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins))))
    (list (svex-eval (ts-draw-state-low) draw) (svex-eval (ts-draw-state-high) draw))))

(defun ts-cdf-model-target (scores words)
  (acl2::ts-target (acl2::ts-draw words) (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores)
    (exp-words)))))

(defund ts-cdf-complete-scan-p (clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins pos
  ram tape)
  (let* ((head-start (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins head-start))
         (mass-start (ts-head-arithmetic-slot-state 262144 head-pins head-start))
         (draw (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after (ts-cdf-draw-entry clears head-pins frame
           mass-pins) (list rst rx)))))
    (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
         (equal (svex-eval (ts-control-phase-form) first) 0)
         (ts-head-logit-frame-realizes-reference-normalization-p
          frame (ts-head-logit-reference-normalization pos ram tape) tape)
         (<= 2048 (len mass-pins)) (ts-head-clock-uncanceled-window-p mass-pins mass-start 0)
         (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
         (equal (svex-eval (ts-control-cancel-form) draw) 0)
         (equal (svex-eval (ts-control-cancel-form) rotate) 0)
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) draw))
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) draw))
         (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins
           (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx) 0)
         (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins
           (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins) 0))))

(defthmd ts-cdf-complete-scan-provides-each-reference-row
  (let ((read (ts-head-arithmetic-slot-env (* 2 row) cdf-pins (ts-cdf-selection-entry clears head-pins frame mass-pins
    rst rx rotate-rst rotate-rx product-pins))) (cross (ts-head-arithmetic-slot-env (1+ (* 2 row)) cdf-pins
      (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))) (scores
        (ts-head-maximum-reference-score-vector pos ram tape)))
    (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins
      cdf-pins pos ram tape) (unsigned-byte-p 9 row))
             (and (equal (svex-eval (ts-control-phase-form) read) 8)
                  (equal (svex-eval (ts-control-core-busy-form) read) 0)
                  (equal (svex-eval (ts-control-phase-form) cross) 9)
                  (equal (svex-eval (ts-control-core-busy-form) cross) 0)
                  (equal (svex-eval (ts-sampler-current-row-form) cross) row)
                  (equal (svex-eval (ts-score-path-read-word-form) cross) (acl2::ts-mass (acl2::ts-maximum scores)
                    (nth row scores) (exp-words)))
                  (equal (svex-eval (ts-product-clock-target-word) cross) (ts-cdf-model-target scores
                    (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))))
  :hints (("Goal" :use (ts-cdf-each-cross-reads-the-executable-reference-mass
    ts-cdf-store-and-read-clocks-fit-their-schedules
                         ts-mass-scan-table-is-the-fixed-reference-exponential
                         (:instance ts-cdf-clock-qualified-run-reads-each-row-with-the-reference-target (n (* 2 row))
                           (plane 0))
                         (:instance ts-cdf-clock-qualified-run-reads-each-row-with-the-reference-target (n (1+
                           (* 2 row))) (plane 0)))
           :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-draw-entry ts-cdf-product-entry
             ts-cdf-selection-entry ts-cdf-generator-words ts-cdf-model-target (:e member-equal) (:e eql))
               (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-complete-scan-initializes-both-registers
  (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins
    pos ram tape)
           (ts-cdf-registers-match-p 0 0 (ts-head-arithmetic-slot-env 0 cdf-pins
             (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))))
  :hints (("Goal" :use ((:instance ts-product-clock-draw-and-masses-feed-the-reference-target
                                   (next-rst (car (nth 0 cdf-pins))) (next-rx (cadr (nth 0 cdf-pins))))
                         (:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
                                    (next-rst rst) (next-rx rx))
                         (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample (next-rst rst)
                           (next-rx rx))
                         (:instance ts-cdf-draw-initializes-a-ready-product (prior
                           (ts-cdf-draw-entry clears head-pins frame mass-pins)))
                         (:instance ts-cdf-product-last-bit-initializes-choice-on-the-scan-history
                                    (k 0) (work 0) (pos 0) (history product-pins) (prior
                                      (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst
                                        rotate-rx))
                                    (word (acl2::ts-draw (ts-cdf-generator-words clears head-pins frame mass-pins rst
                                      rx))) (total (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx
                                        (ts-cdf-draw-entry clears head-pins frame mass-pins))))
                                    (next-rst (car (nth 0 cdf-pins))) (next-rx (cadr (nth 0 cdf-pins)))))
           :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-draw-entry ts-cdf-product-entry
             ts-cdf-selection-entry ts-cdf-generator-words ts-cdf-model-target ts-cdf-registers-match-p
               ts-cdf-clock-initial-slot
                                        ts-cdf-draw-history-reaches-the-product ts-control-live-phase-p)
                                          (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

; Induct over rows. Each pair of fitted clocks adds exactly one model mass.

(defthmd ts-cdf-complete-scan-provides-1024-live-clocks
  (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins
    pos ram tape) (and (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins
      (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins) 0)))
  :hints (("Goal" :in-theory (union-theories '(ts-cdf-complete-scan-p) (theory 'minimal-theory)))))

(defthmd ts-cdf-model-target-is-in-range
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (total (acl2::ts-total (acl2::ts-masses scores
    (acl2::ts-maximum scores) (exp-words)))) (target (ts-cdf-model-target scores words)))
    (and (unsigned-byte-p 40 target) (< target total)))
  :hints (("Goal" :use ((:instance ts-cdf-reference-target-is-representable-and-below-the-sum (word
    (acl2::ts-draw words))))
           :in-theory (union-theories '(ts-cdf-model-target) (theory 'minimal-theory)))))

(defthmd ts-cdf-row-registers-carry-the-reference-fold-across-the-read
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target scores
    (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
    (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins
      cdf-pins pos ram tape) (unsigned-byte-p 9 row) (ts-cdf-registers-match-p
        (ts-mass-scan-reference-prefix-total row scores) (ts-cdf-prefix-choice row scores target)
          (ts-head-arithmetic-slot-env (* 2 row) cdf-pins (ts-cdf-selection-entry clears head-pins frame mass-pins rst
            rx rotate-rst rotate-rx product-pins))))
             (ts-cdf-registers-match-p (ts-mass-scan-reference-prefix-total row scores)
               (ts-cdf-prefix-choice row scores target) (ts-head-arithmetic-slot-env (1+ (* 2 row)) cdf-pins
                 (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))))
  :hints (("Goal" :use (ts-cdf-complete-scan-provides-each-reference-row ts-cdf-complete-scan-provides-1024-live-clocks
                         (:instance ts-cdf-indexed-read-preserves-the-two-registers
                                    (n (* 2 row)) (pins cdf-pins) (prior (ts-cdf-selection-entry clears head-pins frame
                                      mass-pins rst rx rotate-rst rotate-rx product-pins))
                                    (prefix (ts-mass-scan-reference-prefix-total row
                                      (ts-head-maximum-reference-score-vector pos ram tape))) (selected
                                        (ts-cdf-prefix-choice row (ts-head-maximum-reference-score-vector pos ram tape)
                                          (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape)
                                            (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))))
           :in-theory (theory 'ts-cdf-index-arithmetic) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-two-fitted-clocks-advance-one-reference-row
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target scores
    (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
    (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins
      cdf-pins pos ram tape) (unsigned-byte-p 9 row) (ts-cdf-registers-match-p
        (ts-mass-scan-reference-prefix-total row scores) (ts-cdf-prefix-choice row scores target)
          (ts-head-arithmetic-slot-env (* 2 row) cdf-pins (ts-cdf-selection-entry clears head-pins frame mass-pins rst
            rx rotate-rst rotate-rx product-pins))))
             (ts-cdf-registers-match-p (ts-mass-scan-reference-prefix-total (1+ row) scores) (ts-cdf-prefix-choice
               (1+ row) scores target) (ts-head-arithmetic-slot-env (* 2 (1+ row)) cdf-pins
                 (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))))
  :hints (("Goal" :use (ts-cdf-row-registers-carry-the-reference-fold-across-the-read
                         ts-cdf-complete-scan-provides-each-reference-row ts-cdf-complete-scan-provides-1024-live-clocks
                         (:instance ts-cdf-model-target-is-in-range (words (ts-cdf-generator-words clears head-pins
                           frame mass-pins rst rx)))
                         (:instance ts-cdf-one-reference-row-fits-the-physical-datapath (scores
                           (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target
                             (ts-head-maximum-reference-score-vector pos ram tape)
                               (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
                         (:instance ts-mass-scan-reference-prefix-total-step (scores
                           (ts-head-maximum-reference-score-vector pos ram tape)))
                         (:instance ts-cdf-prefix-choice-after-one-row (scores
                           (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target
                             (ts-head-maximum-reference-score-vector pos ram tape)
                               (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
                         (:instance ts-cdf-indexed-cross-advances-the-two-registers
                                    (n (1+ (* 2 row))) (pins cdf-pins) (prior
                                      (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst
                                        rotate-rx product-pins))
                                    (target (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape)
                                      (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))) (mass
                                        (acl2::ts-mass (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos
                                          ram tape)) (nth row (ts-head-maximum-reference-score-vector pos ram tape))
                                            (exp-words)))
                                    (prefix (ts-mass-scan-reference-prefix-total row
                                      (ts-head-maximum-reference-score-vector pos ram tape))) (selected
                                        (ts-cdf-prefix-choice row (ts-head-maximum-reference-score-vector pos ram tape)
                                          (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape)
                                            (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))))
           :in-theory (union-theories '(distributivity) (theory 'ts-cdf-index-arithmetic)) :do-not '(preprocess)
             :do-not-induct t)))

(defthmd ts-cdf-every-completed-row-has-the-reference-prefix-and-choice
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target scores
    (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
    (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins
      cdf-pins pos ram tape) (natp row) (<= row 512))
             (ts-cdf-registers-match-p (ts-mass-scan-reference-prefix-total row scores)
               (ts-cdf-prefix-choice row scores target) (ts-head-arithmetic-slot-env (* 2 row) cdf-pins
                 (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))))
  :hints (("Goal" :induct (ts-mass-scan-reference-prefix-total row (ts-head-maximum-reference-score-vector pos ram
    tape))
           :in-theory (union-theories '((:induction ts-mass-scan-reference-prefix-total))
             (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ((:instance ts-cdf-two-fitted-clocks-advance-one-reference-row (row (1- row))))
           :in-theory (theory 'ts-cdf-index-arithmetic))
          ("Subgoal *1/1" :use ts-cdf-complete-scan-initializes-both-registers
           :expand ((ts-cdf-prefix-choice row (ts-head-maximum-reference-score-vector pos ram tape)
             (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape)
               (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
                 (ts-mass-scan-reference-prefix-total row (ts-head-maximum-reference-score-vector pos ram tape)))
           :in-theory (theory 'ts-cdf-index-arithmetic))))

; At the last crossing the physical write data carries the executable token.

(defthmd ts-cdf-full-prefix-choice-is-the-reference-sampled-token
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target scores words)))
    (equal (ts-cdf-prefix-choice 512 scores target)
           (car (acl2::ts-sample scores (exp-words) words))))
  :hints (("Goal" :use (ts-head-maximum-reference-score-vector-length ts-cdf-model-target-is-in-range
                         (:instance ts-cdf-prefix-choice-is-the-executable-cdf-scan
                                    (rows 512) (scores (ts-head-maximum-reference-score-vector pos ram tape)) (target
                                      (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape)
                                        words)))
                         (:instance ts-mass-scan-take-all-reference-masses-is-the-complete-list (scores
                           (ts-head-maximum-reference-score-vector pos ram tape)))
                         (:instance acl2::ts-scanning-all-masses-returns-the-first-strict-crossing
                                    (acl2::prefix 0) (acl2::row 0) (acl2::selected 0)
                                    (acl2::masses (acl2::ts-masses (ts-head-maximum-reference-score-vector pos ram
                                      tape) (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))
                                        (exp-words)))
                                    (acl2::target (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram
                                      tape) words))))
           :in-theory (union-theories '(acl2::ts-sample ts-cdf-model-target car-cons
                                        (:type-prescription acl2::ts-select) (:type-prescription acl2::ts-total)
                                        (:e unary--) (:e fix)) (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-last-cross-commits-the-executable-sampled-token-to-tape
  (let ((cross (ts-head-arithmetic-slot-env 1023 cdf-pins (ts-cdf-selection-entry clears head-pins frame mass-pins rst
    rx rotate-rst rotate-rx product-pins)))
        (scores (ts-head-maximum-reference-score-vector pos ram tape)) (words
          (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins
      pos ram tape)
             (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
                  (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
                  (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
  :hints (("Goal" :use ((:instance ts-cdf-every-completed-row-has-the-reference-prefix-and-choice (row 511))
                         (:instance ts-cdf-row-registers-carry-the-reference-fold-across-the-read (row 511))
                         (:instance ts-cdf-complete-scan-provides-each-reference-row (row 511))
                         ts-cdf-complete-scan-provides-1024-live-clocks
                         (:instance ts-mass-scan-indexed-edge-has-live-pins (n 1023) (pins cdf-pins) (prior
                           (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                             product-pins)))
                         (:instance ts-cdf-model-target-is-in-range (words (ts-cdf-generator-words clears head-pins
                           frame mass-pins rst rx)))
                         (:instance ts-cdf-one-reference-row-fits-the-physical-datapath
                                    (row 511) (scores (ts-head-maximum-reference-score-vector pos ram tape)) (target
                                      (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape)
                                        (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
                         (:instance ts-cdf-prefix-choice-after-one-row (row 511) (scores
                           (ts-head-maximum-reference-score-vector pos ram tape)) (target (ts-cdf-model-target
                             (ts-head-maximum-reference-score-vector pos ram tape)
                               (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))))
                         (:instance ts-cdf-full-prefix-choice-is-the-reference-sampled-token (words
                           (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
                         ts-mass-scan-table-is-the-fixed-reference-exponential
                         (:instance ts-cdf-final-cross-writes-the-numerically-selected-token (env
                           (ts-head-arithmetic-slot-env 1023 cdf-pins (ts-cdf-selection-entry clears head-pins frame
                             mass-pins rst rx rotate-rst rotate-rx product-pins)))))
           :in-theory (union-theories '(ts-cdf-registers-match-p ts-control-live-phase-p)
             (theory 'ts-cdf-index-arithmetic))
           :do-not '(preprocess) :do-not-induct t)))
