(in-package "SV")
(include-book "fitted-head-trained-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "trained-flat-index" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-logits" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Interpret the physical weight order and activation words in the original model.
(defthmd ts-head-logit-flat-token-weight-is-the-reference-tensor-read
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column))
           (equal (nth (+ (* 64 row) column) (s14-fixed-weight-words))
                  (acl2::tp-read (list :rom :emb 0 row column)
                                 normalized (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal"
           :use ((:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
                            (acl2::addr (list :rom :emb 0 row column))
                            (acl2::ram normalized) (acl2::tape tape)))
           :in-theory (e/d (acl2::s14-model-index-p acl2::s14-model-linear-index
                            acl2::s14-model-role-base assoc-equal
                            s14-fixed-weight-words acl2::s14-flat-canonical-weights)
                           ((:e s14-fixed-weight-words) (:e acl2::s14-flat-canonical-weights)
                            acl2::tp-read acl2::stories260k-fixed-rom
                            (:e acl2::stories260k-fixed-rom) nth (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defun-sk ts-head-logit-frame-realizes-reference-normalization-p (frame normalized tape)
  (forall column
          (implies (unsigned-byte-p 6 column)
                   (let ((word (ts-head-activation-column-word column frame)))
                     (and (unsigned-byte-p 16 word)
                          (equal (logext 16 word)
                                 (acl2::tp-read (list :n column) normalized
                                      (acl2::stories260k-fixed-rom) tape)))))))

(defthmd ts-head-logit-frame-realizing-reference-normalization-is-defined
  (implies (ts-head-logit-frame-realizes-reference-normalization-p frame normalized tape)
           (ts-head-logit-defined-activation-frame-p frame))
  :hints (("Goal"
           :use ((:instance ts-head-logit-frame-realizes-reference-normalization-p-necc
                            (column (ts-head-logit-defined-activation-frame-p-witness frame))))
           :in-theory (union-theories '(ts-head-logit-defined-activation-frame-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthm ts-head-logit-reference-reads-are-integers
  (integerp (acl2::tp-read addr ram rom tape))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable acl2::tp-read))))

(defun ts-head-logit-reference-dot-induction (n row column acc normalized tape)
  (if (zp n) acc
    (ts-head-logit-reference-dot-induction (1- n) row (1+ column)
      (+ acc (* (acl2::tp-read (list :rom :emb 0 row column)
                               normalized (acl2::stories260k-fixed-rom) tape)
                (acl2::tp-read (list :n column) normalized (acl2::stories260k-fixed-rom) tape)))
      normalized tape)))

(defthmd ts-head-logit-model-dot-agrees-with-the-reference-projection
  (implies (and (natp n) (natp column) (<= (+ n column) 64) (integerp acc)
                (unsigned-byte-p 9 row)
                (ts-head-logit-frame-realizes-reference-normalization-p frame normalized tape))
           (equal (+ acc (ts-head-logit-model-row-dot n row column frame))
                  (acl2::s14-dot-scan
                   (acl2::s14-project-terms n column :emb :n 0 row normalized
                                           (acl2::stories260k-fixed-rom) tape) acc)))
  :hints (("Goal"
           :induct (ts-head-logit-reference-dot-induction n row column acc normalized tape)
           :in-theory (e/d (acl2::s14-dot-scan acl2::s14-project-terms
                            ts-head-logit-model-row-dot acl2::s14-m1-op acl2::tp-value)
                           (s14-fixed-weight-words (:e s14-fixed-weight-words)
                            acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
                            acl2::tp-read ts-head-activation-column-word
                            ts-head-logit-frame-realizes-reference-normalization-p
                            nth logext (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-head-logit-flat-token-weight-is-the-reference-tensor-read
                 ts-head-logit-frame-realizes-reference-normalization-p-necc)
           :in-theory (e/d (acl2::s14-dot-scan acl2::s14-project-terms
                            ts-head-logit-model-row-dot acl2::s14-m1-op acl2::tp-value
                            unsigned-byte-p integer-range-p)
                           (s14-fixed-weight-words (:e s14-fixed-weight-words)
                            acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
                            acl2::tp-read ts-head-activation-column-word
                            ts-head-logit-frame-realizes-reference-normalization-p
                            nth logext (tau-system))))))

; Route the signed reference scores to their fitted sampler clocks.
(defun ts-head-logit-reference-normalization (pos ram tape)
  (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos)
                    ram (acl2::stories260k-fixed-rom) tape))

(defun ts-head-logit-reference-row-score (row pos ram tape)
  (let ((rom (acl2::stories260k-fixed-rom)))
    (acl2::tp-read (list :logit row)
                  (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape)
                  rom tape)))

(defthmd ts-head-logit-model-frame-produces-the-original-reference-score
  (implies (and (unsigned-byte-p 9 row)
                (ts-head-logit-frame-realizes-reference-normalization-p
                 frame (ts-head-logit-reference-normalization pos ram tape) tape))
           (and (equal (ts-head-logit-model-row-dot 64 row 0 frame)
                       (ts-head-logit-reference-row-score row pos ram tape))
                (signed-byte-p 40 (ts-head-logit-reference-row-score row pos ram tape))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-model-dot-agrees-with-the-reference-projection
                            (n 64) (column 0) (acc 0)
                            (normalized (ts-head-logit-reference-normalization pos ram tape)))
                 (:instance acl2::s14-all-512-real-trained-logits-fit-their-banks-from-arbitrary-ram
                            (acl2::token row) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape)))
           :in-theory (union-theories '(ts-head-logit-reference-normalization ts-head-logit-reference-row-score
                                        fix-of-number unicity-of-0
                                        unsigned-byte-p integer-range-p natp
                                        (:type-prescription ts-head-logit-reference-reads-are-integers)
                                        (:type-prescription ts-head-logit-model-row-dot)
                                        (:e binary-+) (:e integerp) (:e equal) (:e expt) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-cleared-head-scan-writes-each-reference-score
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) pins prior))
         (score (ts-head-logit-reference-row-score row pos ram tape))
         (word (loghead 40 score)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (equal (svex-eval (ts-control-cancel-form) first) 0)
                  (<= 262144 (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
                  (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                  (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal"
           :use (ts-head-logit-cleared-head-scan-writes-every-model-score-at-its-clock
                 ts-head-logit-model-frame-produces-the-original-reference-score
                 (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined
                            (normalized (ts-head-logit-reference-normalization pos ram tape)))
                 (:instance bitops::cancel-loghead-under-logext
                            (acl2::m 40) (acl2::n 40) (acl2::x (ts-head-logit-reference-row-score row pos ram tape)))
                 (:instance acl2::logext-identity
                            (acl2::size 40) (acl2::i (ts-head-logit-reference-row-score row pos ram tape))))
           :in-theory (union-theories '((:e equal) (:e posp) (:e nfix) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))
