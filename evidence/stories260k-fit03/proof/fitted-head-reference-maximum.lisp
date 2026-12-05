(in-package "SV")
(include-book "fitted-head-sampler-maximum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-head-reference-scores"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

; Read the same signed score vector as the executable reference sampler.

(defun ts-head-maximum-reference-score-vector (pos ram tape)
  (let* ((rom (acl2::stories260k-fixed-rom))
         (scored (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape)))
    (acl2::ts-read-logits 512 scored rom tape)))

(defun ts-head-maximum-reference-read-induction (i count)
  (if (or (zp i) (zp count)) count
    (ts-head-maximum-reference-read-induction (1- i) (1- count))))

(defthmd ts-head-maximum-reference-read-at-index
  (implies (and (natp i) (natp count) (< i count) (<= count 512))
           (equal (nth i (acl2::ts-read-logits count ram rom tape))
                  (acl2::tp-read (list :logit (+ (- 512 count) i)) ram rom tape)))
  :hints (("Goal" :induct (ts-head-maximum-reference-read-induction i count)
           :expand ((acl2::ts-read-logits count ram rom tape))
           :in-theory (e/d (acl2::ts-read-logits nth)
                           (acl2::tp-read (tau-system))))))

(defthmd ts-head-maximum-reference-vector-has-its-indexed-score
  (implies (unsigned-byte-p 9 row)
           (equal (nth row (ts-head-maximum-reference-score-vector pos ram tape))
                  (ts-head-logit-reference-row-score row pos ram tape)))
  :hints (("Goal"
           :use ((:instance ts-head-maximum-reference-read-at-index
                            (i row) (count 512) (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram
                                                   (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(ts-head-maximum-reference-score-vector ts-head-logit-reference-row-score
                                        unsigned-byte-p integer-range-p natp fix-of-number unicity-of-0
                                        (:e binary-+) (:e integerp) (:e natp) (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-specification-maximum-of-one-more-score
  (equal (acl2::ts-maximum (append scores (list score)))
         (if (consp scores)
             (max (acl2::ts-maximum scores) (ifix score))
           (ifix score)))
  :hints (("Goal" :induct (acl2::ts-maximum scores)
           :in-theory (union-theories '((:induction acl2::ts-maximum) acl2::ts-maximum
                                        binary-append max ifix car-cons cdr-cons
                                        (:e consp) (:e integerp) (:e equal) (:e not))
                                      (theory 'minimal-theory)))))

(defthmd ts-head-maximum-signed-pick-is-the-reference-comparison
  (implies (signed-byte-p 40 score)
           (equal (logext 40 (ts-head-maximum-pick-word row old (loghead 40 score)))
                  (if (equal row 0) score (max (logext 40 old) score))))
  :hints (("Goal"
           :use ((:instance bitops::cancel-loghead-under-logext
                            (acl2::m 40) (acl2::n 40) (acl2::x score))
                 (:instance acl2::logext-identity (acl2::size 40) (acl2::i score)))
           :in-theory (union-theories '(ts-head-maximum-pick-word max signed-byte-p integer-range-p
                                        (:type-prescription acl2::logext-type) (:e expt) (:e nfix) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Relate the chronological left fold to the maximum of the reference vector.

(defthmd ts-head-maximum-reference-read-has-the-requested-length
  (equal (len (acl2::ts-read-logits count ram rom tape)) (nfix count))
  :hints (("Goal" :induct (acl2::ts-read-logits count ram rom tape)
           :expand ((acl2::ts-read-logits count ram rom tape))
           :in-theory (e/d (acl2::ts-read-logits len nfix)
                           (acl2::tp-read (tau-system))))))

(defthmd ts-head-maximum-reference-score-vector-length
  (equal (len (ts-head-maximum-reference-score-vector pos ram tape)) 512)
  :hints (("Goal" :in-theory (union-theories '(ts-head-maximum-reference-score-vector
                                               ts-head-maximum-reference-read-has-the-requested-length
                                               (:e nfix) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-head-maximum-model-fold-matches-the-reference-prefix-step
  (let ((scores (ts-head-maximum-reference-score-vector pos ram tape)))
    (implies (and (unsigned-byte-p 9 row)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (or (equal row 0)
                      (equal (logext 40 (ts-head-maximum-model-rows row frame 0))
                             (acl2::ts-maximum (take row scores)))))
             (equal (logext 40 (ts-head-maximum-model-rows (1+ row) frame 0))
                    (acl2::ts-maximum (take (1+ row) scores)))))
  :hints (("Goal"
           :use (ts-head-logit-model-frame-produces-the-original-reference-score
                 ts-head-maximum-reference-vector-has-its-indexed-score
                 ts-head-maximum-reference-score-vector-length
                 (:instance ts-head-logit-take-successor-splits-off-one-sample
                            (n row) (pins (ts-head-maximum-reference-score-vector pos ram tape)))
                 (:instance ts-head-maximum-specification-maximum-of-one-more-score
                            (scores (take row (ts-head-maximum-reference-score-vector pos ram tape)))
                            (score (ts-head-logit-reference-row-score row pos ram tape)))
                 (:instance ts-head-maximum-model-rows-step (initial 0))
                 (:instance ts-head-maximum-signed-pick-is-the-reference-comparison
                            (old (ts-head-maximum-model-rows row frame 0))
                            (score (ts-head-logit-reference-row-score row pos ram tape))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p signed-byte-p natp zp ifix
                                        acl2::consp-of-take
                                        (:e natp) (:e integerp) (:e expt)
                                        (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-model-fold-matches-the-reference-prefix
  (implies (and (posp rows) (<= rows 512)
                (ts-head-logit-frame-realizes-reference-normalization-p
                 frame (ts-head-logit-reference-normalization pos ram tape) tape))
           (equal (logext 40 (ts-head-maximum-model-rows rows frame 0))
                  (acl2::ts-maximum (take rows (ts-head-maximum-reference-score-vector pos ram tape)))))
  :hints (("Goal" :induct (ts-head-maximum-model-rows rows frame 0)
           :in-theory (union-theories '((:induction ts-head-maximum-model-rows) posp natp zp
                                        (:e natp) (:e posp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-maximum-model-fold-matches-the-reference-prefix-step (row (1- rows))))
           :in-theory (union-theories '(zp posp natp unsigned-byte-p integer-range-p
                                        fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e expt) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp posp natp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

; Observe the fitted phase and maximum with the next serial and reset pins.

(defthmd ts-head-maximum-state-and-phase-are-independent-of-next-pin-sample
  (let* ((prior (ts-row-replay clears frame))
         (state (ts-head-arithmetic-slot-state 262144 pins prior))
         (fixed (ts-head-arithmetic-slot-env 262144 pins prior))
         (next (ts-row-edge-env next-rst next-rx state)))
    (implies (ts-head-maximum-qualified-scan-p clears pins frame)
             (and (equal (svex-eval (ts-control-phase-form) next)
                         (svex-eval (ts-control-phase-form) fixed))
                  (equal (svex-eval (ts-score-path-best-form) next)
                         (svex-eval (ts-score-path-best-form) fixed)))))
  :hints (("Goal"
           :use (ts-head-maximum-qualified-scan-starts-at-the-first-mac
                 (:instance ts-head-maximum-indexed-head-clock-is-live
                            (n 262143) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n 262143) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth 262143 pins))
                            (prior (ts-head-arithmetic-slot-state 262143 pins (ts-row-replay clears frame))))
                 (:instance ts-control-next-phase-is-observed-at-the-next-clock
                            (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 pins (ts-row-replay clears frame))))
                 (:instance ts-control-next-phase-is-observed-at-the-next-clock
                            (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
                            (next-rst (car (nth 262144 pins))) (next-rx (cadr (nth 262144 pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 pins (ts-row-replay clears frame))))
                 (:instance ts-score-path-maximum-state-at-the-next-edge
                            (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 pins (ts-row-replay clears frame))))
                 (:instance ts-score-path-maximum-state-at-the-next-edge
                            (rst (car (nth 262143 pins))) (rx (cadr (nth 262143 pins)))
                            (next-rst (car (nth 262144 pins))) (next-rx (cadr (nth 262144 pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        (:e natp) (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-reference-score-vector-is-complete
  (equal (take 512 (ts-head-maximum-reference-score-vector pos ram tape))
         (ts-head-maximum-reference-score-vector pos ram tape))
  :hints (("Goal"
           :use (ts-head-maximum-reference-score-vector-length
                 (:instance acl2::take-of-len-free
                            (acl2::len 512) (acl2::x (ts-head-maximum-reference-score-vector pos ram tape))))
           :in-theory (union-theories '(ts-head-maximum-reference-score-vector
                                        (:type-prescription acl2::ts-read-logits)
                                        acl2::list-fix-when-true-listp (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-fitted-sampler-starts-with-the-original-reference-maximum
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (state (ts-head-arithmetic-slot-state 262144 pins prior))
         (next (ts-row-edge-env next-rst next-rx state)))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape))
             (and (equal (svex-eval (ts-control-phase-form) next) 1)
                  (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
                  (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                         (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))))))
  :hints (("Goal"
           :use (ts-head-maximum-state-and-phase-are-independent-of-next-pin-sample
                 ts-head-maximum-first-sampler-read-has-the-completed-model-maximum
                 ts-head-maximum-reference-score-vector-is-complete
                 (:instance ts-head-maximum-model-fold-matches-the-reference-prefix (rows 512))
                 (:instance ts-head-maximum-model-is-defined-after-row-zero (rows 512) (initial 0)))
           :in-theory (union-theories '((:e posp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
