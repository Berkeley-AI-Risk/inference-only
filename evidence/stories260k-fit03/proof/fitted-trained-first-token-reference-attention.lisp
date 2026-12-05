; Match the first-token fitted attention output to the actual reference
; layer's attention blocks and the output-projection entry predicate.
(in-package "SV")
(include-book "fitted-trained-first-token-attention-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-vtr-one-causal-weight-cancels
 (implies (and (posp weight) (integerp value))
   (equal (acl2::s14-m1-op :div (acl2::s14-m1-op :mac 0 weight value) weight 0) value))
 :hints (("Goal" :in-theory (enable acl2::s14-m1-op acl2::tp-value round posp)
          :do-not-induct t))))
(local (defthmd ts-vtr-probability-positive
 (acl2::s14-probability-p (acl2::s14-exp-selected-by-score h j ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use ((:instance acl2::s14-m1-fixed-exp-read-is-positive-at-every-legal-index
    (acl2::i (max 0 (min 4096 (acl2::s14-score-difference h j ram (acl2::stories260k-fixed-rom) tape))))
    (acl2::ram ram) (acl2::tape tape)))
  :in-theory (e/d (acl2::s14-probability-p acl2::s14-integer-between acl2::s14-score-difference acl2::s14-exp-selected-by-score
                   acl2::s14-m1-op acl2::tp-value posp)
                  (acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom) acl2::tp-read))
  :do-not-induct t))))

(local (defthmd ts-vtr-add-zero-probability
 (implies (integerp w) (equal (acl2::s14-m1-op :add 0 w 0) w))
 :hints (("Goal" :in-theory (enable acl2::s14-m1-op acl2::tp-value)))))

(local (defthmd ts-vtr-first-reference-attention-is-the-single-cached-value
 (let* ((v (acl2::tp-read (list :vc 0 0 (+ (* 8 (floor h 2)) k)) at (acl2::stories260k-fixed-rom) tape))
        (out (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend 0 0)) at (acl2::stories260k-fixed-rom) tape)))
   (implies (and (unsigned-byte-p 3 h) (unsigned-byte-p 3 k)
                 (equal (acl2::tp-read (list :sum h) at (acl2::stories260k-fixed-rom) tape) 0))
    (equal (acl2::tp-read (list :att (+ (* 8 h) k)) out (acl2::stories260k-fixed-rom) tape) v)))
 :hints (("Goal" :use (
     (:instance acl2::s14-real-attention-suffix-returns-the-model-ratio (acl2::ell 0) (acl2::pos 0)
        (acl2::ram at) (acl2::h h) (acl2::k k) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
     (:instance ts-vtr-probability-positive (ram at) (j 0))
     (:instance ts-vtr-one-causal-weight-cancels
        (weight (acl2::s14-exp-selected-by-score h 0 at (acl2::stories260k-fixed-rom) tape))
        (value (acl2::tp-read (list :vc 0 0 (+ (* 8 (floor h 2)) k)) at (acl2::stories260k-fixed-rom) tape))))
     :expand ((:free (pairs) (acl2::s14-dot-scan pairs 0)) (:free (pairs) (acl2::s14-probability-scan pairs 0)))
     :in-theory (union-theories '(acl2::s14-attention-model-pairs acl2::s14-dot-scan acl2::s14-probability-scan
       ts-vtr-add-zero-probability acl2::s14-probability-p acl2::s14-integer-between unsigned-byte-p integer-range-p (:e expt)
       (:type-prescription acl2::tp-read) acl2::unicity-of-0 fix natp posp endp car-cons cdr-cons
       (:e zp) (:e natp) (:e posp) (:e <) (:e binary-+) (:e consp) (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vtr-attention-blocks-are-layer-blocks-15-through-23
 (equal (take 24 (acl2::tp-layer 0 0))
        (append (take 15 (acl2::tp-layer 0 0)) (acl2::tp-attend 0 0)))
 :hints (("Goal" :in-theory (enable acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-block)))))
(local (defthmd ts-vtr-split-reference-attention
 (equal (acl2::tp-run-plan (acl2::tp-attend 0 0) before rom tape)
        (acl2::tp-run-plan (nthcdr 5 (acl2::tp-attend 0 0))
          (acl2::s14-attention-before-prob 0 0 before rom tape) rom tape))
 :hints (("Goal" :in-theory (e/d (acl2::tp-attend acl2::tp-run-plan acl2::s14-attention-before-prob acl2::tp-block)
    (acl2::tp-run-block acl2::tp-count acl2::s14-reference-span-is-the-m1-block-suffix)) :do-not-induct t))))
(local (defthmd ts-vtr-first-reference-value-preserved-after-cache-copy
 (implies (and (natp row) (< row 32))
   (equal (ts-rmodel-read :v row before tape)
          (acl2::tp-read (list :vc 0 0 row)
             (acl2::s14-attention-before-prob 0 0 before (acl2::stories260k-fixed-rom) tape)
             (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use (
      (:instance acl2::s14-complete-real-cache-copy-address-and-source
        (acl2::b :vc) (acl2::layer 0) (acl2::time 0) (acl2::q row) (acl2::ell 0) (acl2::pos 0)
        (acl2::ram before) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
      (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
        (acl2::addr (list :vc 0 0 row)) (acl2::plan (take 4 (cdr (acl2::tp-attend 0 0))))
        (acl2::ram (acl2::tp-run-block (acl2::tp-count (car (acl2::tp-attend 0 0)))
            (car (acl2::tp-attend 0 0)) before (acl2::stories260k-fixed-rom) tape))
        (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (e/d (ts-rmodel-read acl2::s14-attention-before-prob acl2::s14-cache-bank-p acl2::s14-cache-source-bank
      acl2::tp-attend acl2::tp-block acl2::tp-run-plan acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank)
      (acl2::tp-run-block acl2::tp-read acl2::s14-reference-span-is-the-m1-block-suffix
        acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
    :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-vtr-reference-row-coordinate-bits
 (let* ((col (loghead 6 i)) (h (logtail 3 col)) (k (loghead 3 col))
        (row (ts-krd-row h k)))
  (and (unsigned-byte-p 3 h) (unsigned-byte-p 3 k) (unsigned-byte-p 5 row)
       (equal (+ (* 8 h) k) col) (equal (+ (* 8 (floor h 2)) k) row)))
 :rule-classes nil))
(local (defthmd ts-vtr-reference-row-coordinate
 (let* ((h (logtail 3 col)) (k (loghead 3 col)) (row (ts-krd-row h k)))
  (implies (unsigned-byte-p 6 col)
   (and (unsigned-byte-p 3 h) (unsigned-byte-p 3 k) (unsigned-byte-p 5 row)
        (equal (+ (* 8 h) k) col) (equal (+ (* 8 (floor h 2)) k) row))))
 :hints (("Goal" :use ((:instance ts-vtr-reference-row-coordinate-bits (i col)))
  :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-vtr-reference-cut
 (equal (ts-fj-layer-state 24 0 0 ram tape)
        (acl2::tp-run-plan (acl2::tp-attend 0 0) (ts-fj-layer-state 15 0 0 ram tape)
             (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use (ts-vtr-attention-blocks-are-layer-blocks-15-through-23
    (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
     (acl2::p (take 15 (acl2::tp-layer 0 0))) (acl2::q (acl2::tp-attend 0 0))
     (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-fj-layer-state acl2::s14-m1-layer-state) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vtr-reference-selected-value
 (let ((row (ts-krd-row (logtail 3 column) (loghead 3 column))))
   (implies (unsigned-byte-p 6 column)
    (and (equal (ts-rmodel-read :att column (ts-fj-layer-state 24 0 0 ram tape) tape)
             (ts-rmodel-read :v row (ts-fj-layer-state 15 0 0 ram tape) tape))
        (signed-byte-p 16 (ts-rmodel-read :v row (ts-fj-layer-state 15 0 0 ram tape) tape)))))
 :hints (("Goal" :use ((:instance ts-vtr-reference-row-coordinate (col column)) ts-vtr-reference-cut
   (:instance ts-vtr-split-reference-attention (before (ts-fj-layer-state 15 0 0 ram tape))
     (rom (acl2::stories260k-fixed-rom)))
   (:instance acl2::s14-attention-initial-state-has-zero-sums-at-the-lut-block
     (acl2::ell 0) (acl2::pos 0) (acl2::h (logtail 3 column)) (acl2::ram (ts-fj-layer-state 15 0 0 ram tape))
     (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
   (:instance ts-vtr-first-reference-attention-is-the-single-cached-value
     (h (logtail 3 column)) (k (loghead 3 column))
     (at (acl2::s14-attention-before-prob 0 0 (ts-fj-layer-state 15 0 0 ram tape) (acl2::stories260k-fixed-rom) tape)))
   (:instance ts-vtr-first-reference-value-preserved-after-cache-copy
     (row (ts-krd-row (logtail 3 column) (loghead 3 column))) (before (ts-fj-layer-state 15 0 0 ram tape)))
   (:instance acl2::s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
     (acl2::ell 0) (acl2::pos 0) (acl2::i (ts-krd-row (logtail 3 column) (loghead 3 column)))
     (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
 :in-theory (union-theories '(ts-rmodel-read ts-fj-layer-state acl2::s14-m1-layer-state acl2::s14-layer-before-kv
        acl2::unsigned-byte-p-forward unsigned-byte-p integer-range-p natp (:e expt) (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-vtr-signed-sixteen-bit-word-is-unchanged-by-the-two-physical-widths
 (implies (signed-byte-p 16 x)
  (and (unsigned-byte-p 16 (loghead 16 (loghead 40 x)))
       (equal (logext 16 (loghead 16 (loghead 40 x))) x)))
 :rule-classes nil))

(defthmd ts-vtr-first-token-attention-lanes-agree-with-the-executed-reference-layer
 (let* ((st (ts-mp-state-at (ts-vnt-end 0) pins prior))
        (model (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (unsigned-byte-p 6 column)
       (ts-nc-live-window-p (ts-vnt-end 0) pins prior))
   (ts-pair-source-agrees-p 55 column st model tape)))
 :hints (("Goal" :use (ts-vtf-the-first-token-attention-output-is-exactly-the-original-trained-value-vector
    (:instance ts-vtr-reference-selected-value (ram (ts-qjoin-embedded 0 ram tape)))
    (:instance ts-vtr-signed-sixteen-bit-word-is-unchanged-by-the-two-physical-widths
      (x (ts-rmodel-read :v (ts-krd-row (logtail 3 column) (loghead 3 column))
          (ts-fj-layer-state 15 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape))))
   :in-theory (union-theories '(ts-pair-source-agrees-p ts-vtf-first-model-word ts-kwalk-model-word
        ts-rmodel-read (:e ts-pair-gate-p) (:e ts-pr-input-bank)
        (:e unsigned-byte-p) (:e nfix) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-vtr-projection-column-width
 (implies (and (natp j) (< j (ts-pr-columns 55))) (unsigned-byte-p 6 j))
 :hints (("Goal" :in-theory (enable ts-pr-columns unsigned-byte-p integer-range-p natp)))))
(defthmd ts-vtr-at-the-first-output-projection-the-whole-input-vector-is-the-reference-attention-vector
 (let* ((end (ts-vnt-end 0)) (st (ts-mp-state-at end pins prior))
        (model (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape)))
  (implies (and (ts-pt-origin 0 limit pins prior tape) (ts-nc-live-window-p end pins prior))
    (and (ts-src-input-vector-agrees-p 55 st model tape)
         (ts-resreg-state-p (ts-outwalk-coordinate 55 0 0 0 limit) (nth end pins) st))))
 :hints (("Goal" :use (
   (:instance ts-vtr-first-token-attention-lanes-agree-with-the-executed-reference-layer
     (column (ts-src-input-vector-agrees-p-witness 55 (ts-mp-state-at (ts-vnt-end 0) pins prior)
              (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape)))
   (:instance ts-vtr-projection-column-width
     (j (ts-src-input-vector-agrees-p-witness 55 (ts-mp-state-at (ts-vnt-end 0) pins prior)
              (ts-fj-layer-state 24 0 0 (ts-qjoin-embedded 0 ram tape) tape) tape)))
   (:instance ts-vtc-at-the-first-token-all-64-projection-lanes-are-determined-from-the-original-tape (column 0) (ram nil)))
  :in-theory (union-theories '(ts-src-input-vector-agrees-p ts-outwalk-coordinate ts-awalk-point
     (:e ts-outwalk-site) (:e ts-outwalk-age) (:e ts-outwalk-row) (:e ts-outwalk-column)
     (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
