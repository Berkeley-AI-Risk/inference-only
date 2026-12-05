; Compute the complete 172-row SwiGLU block from the two original activation arrays on the sampled circuit.
(in-package "SV")
(include-book "fitted-trained-swiglu-divider-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-fy-trained-exponential-table (equal (exp-words) (acl2::s14-flat-canonical-exp))))
(local (defthmd ts-fy-physical-exponential-equals-trained-read
 (implies (and (natp i) (<= i 4096))
   (equal (nth i (exp-words)) (acl2::tp-read (list :rom :exp 0 0 i) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use (ts-fy-trained-exponential-table
        (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
         (acl2::addr (list :rom :exp 0 0 i)) (acl2::ram ram) (acl2::tape tape)))
   :in-theory (e/d (acl2::s14-model-index-p acl2::s14-model-linear-index acl2::s14-model-role-base assoc-equal acl2::tp-product natp)
                   (exp-words (:e exp-words) acl2::s14-flat-canonical-exp (:e acl2::s14-flat-canonical-exp)
                    acl2::tp-read acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom) nth))
   :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-fy-activation-signs
 (implies (signed-byte-p 16 g)
  (and (equal (logext 40 (loghead 40 g)) g) (equal (logext 47 g) g) (equal (logext 33 g) g)
       (equal (logext 64 (loghead 64 (abs g))) (abs g)))) :rule-classes nil))
(local (fgl::def-fgl-thm ts-fy-signed-47-encoding
 (implies (signed-byte-p 47 x) (equal (logext 47 (loghead 64 x)) x)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-fy-signed-33-encoding
 (implies (signed-byte-p 33 x) (equal (logext 33 (loghead 64 x)) x)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-fy-signed-64-encoding
 (implies (signed-byte-p 64 x) (equal (logext 64 (loghead 64 x)) x)) :rule-classes nil))
(local (defthmd ts-fy-positive-den-encoding
 (implies (and (signed-byte-p 41 x) (posp x)) (and (equal (loghead 64 x) x) (unsigned-byte-p 63 x)))
 :hints (("Goal" :use ((:instance acl2::loghead-identity (acl2::size 64) (acl2::i x)))
  :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p posp) :do-not-induct t))))
(local (defthmd ts-fy-probability-encoding
 (implies (unsigned-byte-p 31 x) (equal (logext 32 x) x))
 :hints (("Goal" :use ((:instance acl2::logext-identity (acl2::size 32) (acl2::i x)))
  :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p) :do-not-induct t))))
(local (defthmd ts-fy-clamped-magnitude-index
 (implies (signed-byte-p 16 g)
  (let ((idx (s14-exp-index-of (loghead 64 (ts-fv-model 75 (loghead 40 g) 0)))))
   (and (equal idx (max 0 (min 4096 (acl2::s14-m1-op :abs g 0 0)))) (natp idx) (<= idx 4096))))
 :hints (("Goal" :use (ts-fy-activation-signs)
  :in-theory (e/d (s14-exp-index-of ts-fv-model acl2::s14-m1-op acl2::tp-value abs min max natp signed-byte-p integer-range-p)
                  (logext loghead (:e loghead) (:e logext))) :do-not-induct t))))
(local (defthmd ts-fy-the-trained-lookup-at-the-original-gate
 (implies (signed-byte-p 16 g)
  (let* ((a (loghead 64 (ts-fv-model 75 (loghead 40 g) 0))) (e (acl2::s14-swiglu-exp g ram (acl2::stories260k-fixed-rom) tape)))
   (and (equal (ts-fs-lut a) e) (acl2::s14-probability-p e) (unsigned-byte-p 31 e))))
 :hints (("Goal" :use (ts-fy-clamped-magnitude-index
   (:instance ts-fy-physical-exponential-equals-trained-read (i (s14-exp-index-of (loghead 64 (ts-fv-model 75 (loghead 40 g) 0)))))
   (:instance s14-exp-index-bounds (a (loghead 64 (ts-fv-model 75 (loghead 40 g) 0))))
   (:instance s14-exp-legal-model-word (i (s14-exp-index-of (loghead 64 (ts-fv-model 75 (loghead 40 g) 0))))))
   :in-theory (union-theories '(ts-fs-lut acl2::s14-probability-p acl2::s14-integer-between acl2::s14-swiglu-exp
        bitops::unsigned-byte-p-of-loghead posp (:e nfix) (:e integerp) (:e <) (:e equal) (:t loghead)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fy-the-scalar-and-multiply-stages-implement-the-trained-operations
 (implies (and (signed-byte-p 16 g) (signed-byte-p 16 u) (acl2::s14-probability-p e) (unsigned-byte-p 31 e))
  (let* ((gw (loghead 40 g)) (uw (loghead 40 u))
         (selected (loghead 64 (ts-fv-model 77 gw e))) (pair (ts-fs-multiply 78 gw uw))
         (num (ts-fs-multiply 79 pair selected)) (base (loghead 64 (ts-fv-model 80 0 e)))
         (den (ts-fs-multiply 81 base 256)))
    (and (equal (logext 64 num) (acl2::s14-swiglu-num g u e))
         (unsigned-byte-p 64 num) (equal den (acl2::s14-swiglu-den e)) (unsigned-byte-p 63 den) (posp den))))
 :hints (("Goal"
   :use (ts-fy-activation-signs (:instance ts-fy-activation-signs (g u))
      (:instance ts-fy-probability-encoding (x e))
      (:instance acl2::s14-m1-swiglu-products-and-positive-divisor-fit (acl2::gate g) (acl2::up u) (acl2::e e))
      (:instance ts-fy-signed-47-encoding (x (acl2::s14-m1-op :mul g u 0)))
      (:instance ts-fy-signed-33-encoding (x (acl2::s14-m1-op :sign-select g e 1073741824)))
      (:instance ts-fy-signed-64-encoding (x (acl2::s14-swiglu-num g u e)))
      (:instance ts-fy-signed-47-encoding (x (acl2::s14-m1-op :add 1073741824 e 0)))
      (:instance ts-fy-positive-den-encoding (x (acl2::s14-swiglu-den e))))
   :in-theory (union-theories '(ts-fs-multiply ts-fv-model acl2::s14-swiglu-num acl2::s14-swiglu-den
            acl2::s14-m1-op acl2::tp-value bitops::unsigned-byte-p-of-loghead (:e nfix) (:e logext)
            nth (:e zp) (:e binary-+) (:e loghead) (:e consp) car-cons cdr-cons (:e car) (:e cdr) (:e equal) (:e eqlablep) (:e <) (:e integerp))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fy-the-two-divider-operands-are-the-models-signed-numerator-and-positive-denominator
 (implies (and (signed-byte-p 16 g) (signed-byte-p 16 u))
  (let* ((e (acl2::s14-swiglu-exp g ram (acl2::stories260k-fixed-rom) tape)) (gw (loghead 40 g)) (uw (loghead 40 u))
         (num (ts-fs-stage 79 gw uw)) (den (ts-fs-stage 81 gw uw)))
    (and (equal (logext 64 num) (acl2::s14-swiglu-num g u e))
         (unsigned-byte-p 64 num) (equal den (acl2::s14-swiglu-den e)) (unsigned-byte-p 63 den) (posp den))))
 :hints (("Goal" :use (ts-fy-the-trained-lookup-at-the-original-gate
           (:instance ts-fy-the-scalar-and-multiply-stages-implement-the-trained-operations
              (e (acl2::s14-swiglu-exp g ram (acl2::stories260k-fixed-rom) tape))))
     :in-theory (union-theories '(ts-fs-stage (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-fy-input (gatep row ram tape)
 (acl2::tp-read (list (if gatep :gate :up) row) ram (acl2::stories260k-fixed-rom) tape))
(defun ts-fy-entry-p (row ram tape prior)
 (let ((g (ts-fy-input t row ram tape)) (u (ts-fy-input nil row ram tape)))
   (and (signed-byte-p 16 g) (signed-byte-p 16 u)
        (ts-fs-initial-p row (loghead 40 g) (loghead 40 u) prior))))
(defun ts-fy-model-cell (row ell pos ram tape)
 (let* ((rom (acl2::stories260k-fixed-rom)) (block (acl2::s14-swiglu-block ell pos))
        (out (acl2::tp-run-block (acl2::tp-count block) block ram rom tape)))
   (acl2::tp-read (list :gate row) out rom tape)))
(defthmd ts-fy-at-the-divider-issue-the-actual-ports-represent-the-trained-operations
 (let* ((env (ts-mp-env-at 58 pins prior))
        (g (ts-fy-input t row ram tape)) (u (ts-fy-input nil row ram tape))
        (e (acl2::s14-swiglu-exp g ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-fs-run-p row pins prior) (ts-fy-entry-p row ram tape prior))
    (and (ts-fd-operands-p 82 env)
         (equal (logext 64 (svex-eval (ts-fd-numerator 82) env)) (acl2::s14-swiglu-num g u e))
         (equal (svex-eval (ts-fd-denominator 82) env) (acl2::s14-swiglu-den e)))))
 :hints (("Goal" :use ((:instance ts-fs-the-core-produces-both-divider-operands-from-the-same-original-gate-and-up-row
                (g (loghead 40 (ts-fy-input t row ram tape))) (u (loghead 40 (ts-fy-input nil row ram tape))))
           (:instance ts-fy-the-two-divider-operands-are-the-models-signed-numerator-and-positive-denominator
                (g (ts-fy-input t row ram tape)) (u (ts-fy-input nil row ram tape))))
    :in-theory (union-theories '(ts-fy-entry-p ts-fd-operands-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-fy-preclip (pins digits terminal held store prior)
 (ts-row-replay (ts-qn-window-pins (nth 58 pins) digits terminal held store) (ts-mp-state-at 58 pins prior)))
(defun ts-fy-row-window-p (row pins digits terminal held store clips prior)
 (and (ts-fs-run-p row pins prior)
      (ts-fd-window-p 82 (nth 58 pins) digits terminal held store (ts-mp-state-at 58 pins prior))
      (ts-fc-window-p 8 83 row clips (ts-fy-preclip pins digits terminal held store prior))))
(local (fgl::def-fgl-thm ts-fy-saturated-cell-encoding
 (implies (unsigned-byte-p 40 word) (equal (loghead 40 (logext 40 word)) word)) :rule-classes nil))
(local (defthmd ts-fy-written-cell-is-a-defined-forty-bit-word
 (let* ((pre (ts-mp-state-at 58 pins prior)) (issue (nth 58 pins))
        (word (ts-gw-word t row (ts-mp-state-at 8 clips (ts-fy-preclip pins digits terminal held store prior)))))
  (implies (and (ts-fy-row-window-p row pins digits terminal held store clips prior)
                (ts-fd-operands-p 82 (ts-qn-env issue pre))) (unsigned-byte-p 40 word)))
 :hints (("Goal" :use ((:instance ts-fd-feed-forward-division-and-clipping-write-the-model-integer
            (pc 82) (probe row) (issue (nth 58 pins)) (prior (ts-mp-state-at 58 pins prior))))
  :in-theory (union-theories '(ts-fy-row-window-p ts-fy-preclip ts-fs-run-p bitops::unsigned-byte-p-incr
       bitops::unsigned-byte-p-of-loghead (:e nfix) (:e natp) (:e integerp) (:e <)
       (:e member-equal) (:e binary-+) (:e ts-fc-gate-bank-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fy-the-nine-fitted-instructions-write-the-trained-swiglu-activation-from-its-two-original-inputs
 (let* ((before (ts-fy-preclip pins digits terminal held store prior)) (after (ts-mp-state-at 8 clips before))
        (word (ts-gw-word t row after)) (trained (ts-fy-model-cell row ell pos ram tape)))
   (implies (and (ts-fy-row-window-p row pins digits terminal held store clips prior) (ts-fy-entry-p row ram tape prior))
      (and (equal (logext 40 word) trained) (equal word (loghead 40 trained)))))
 :hints (("Goal"
  :use (ts-fy-at-the-divider-issue-the-actual-ports-represent-the-trained-operations
        ts-fy-written-cell-is-a-defined-forty-bit-word
        (:instance ts-fy-saturated-cell-encoding
            (word (ts-gw-word t row (ts-mp-state-at 8 clips (ts-fy-preclip pins digits terminal held store prior)))))
        (:instance ts-fd-the-final-gate-write-matches-the-trained-swiglu-row
            (issue (nth 58 pins)) (prior (ts-mp-state-at 58 pins prior))))
  :in-theory (union-theories '(ts-fy-row-window-p ts-fy-preclip ts-fy-input ts-fy-model-cell ts-fs-run-p ts-mp-env-at (:e equal))
                 (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-fl-count (n) (if (zp n) 0 (1+ (ts-fl-count (1- n))))))
(local (defthmd ts-fl-the-initial-instructions-do-not-write-the-gate-or-up-arrays
 (implies (and (natp i) (< i 58) (booleanp gatep))
    (and (unsigned-byte-p 8 (ts-fs-pc i)) (not (member-equal (ts-fs-pc i) (ts-gw-writers gatep)))))
 :hints (("Goal" :cases ((equal i 0) (equal i 1) (equal i 2) (equal i 3) (equal i 4) (equal i 5) (equal i 6) (equal i 7) (equal i 8) (equal i 9) (equal i 10) (equal i 11) (equal i 12) (equal i 13) (equal i 14) (equal i 15) (equal i 16) (equal i 17) (equal i 18) (equal i 19) (equal i 20) (equal i 21) (equal i 22) (equal i 23) (equal i 24) (equal i 25) (equal i 26) (equal i 27) (equal i 28) (equal i 29) (equal i 30) (equal i 31) (equal i 32) (equal i 33) (equal i 34) (equal i 35) (equal i 36) (equal i 37) (equal i 38) (equal i 39) (equal i 40) (equal i 41) (equal i 42) (equal i 43) (equal i 44) (equal i 45) (equal i 46) (equal i 47) (equal i 48) (equal i 49) (equal i 50) (equal i 51) (equal i 52) (equal i 53) (equal i 54) (equal i 55) (equal i 56) (equal i 57))
    :in-theory (enable ts-fs-pc ts-gw-writers member-equal unsigned-byte-p integer-range-p)))))
(local (defthmd ts-fl-before-the-divider-both-arrays-are-framed
 (implies (and (ts-fs-run-p row pins prior) (booleanp gatep) (natp n) (<= n 58))
    (ts-ft-ram-span-p n gatep pins prior))
 :hints (("Goal" :induct (ts-fl-count n) :in-theory (e/d (ts-fl-count ts-ft-ram-span-p)
             (ts-fs-run-p ts-qn-bits-p ts-mp-env-at nth ts-gw-writers ts-launch-observe svex-eval)))
   ("Subgoal *1/2" :use ((:instance ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset (i (1- n)))
                (:instance ts-fl-the-initial-instructions-do-not-write-the-gate-or-up-arrays (i (1- n))))
     :in-theory (e/d (ts-ft-ram-span-p ts-factor-clock-p)
             (ts-fs-run-p ts-fs-pc ts-fs-age ts-qn-bits-p ts-mp-env-at nth ts-gw-writers ts-launch-observe svex-eval))))))
(defun ts-fl-divider-pins-p (pins prior)
 (if (endp pins) t (and (ts-qn-bits-p (car pins))
      (equal (svex-eval (ts-launch-observe :pc) (ts-qn-env (car pins) prior)) 82)
      (ts-fl-divider-pins-p (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-fl-every-divider-clock-preserves-both-arrays
 (implies (and (ts-fl-divider-pins-p pins prior) (booleanp gatep) (unsigned-byte-p 9 probe))
   (equal (ts-gw-word gatep probe (ts-row-replay pins prior)) (ts-gw-word gatep probe prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
    :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-fl-divider-pins-p endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases (gatep) :use ((:instance ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell (p (car pins))))
    :in-theory (union-theories '(ts-row-replay ts-fl-divider-pins-p ts-gw-writers endp (:e booleanp) (:e ts-gw-writers) (:e member-equal)
         (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fl-the-final-clipping-instruction-frames-the-up-array
 (implies (ts-fc-window-p n 83 row clips prior) (ts-ft-ram-span-p n nil clips prior))
 :hints (("Goal" :induct (ts-fl-count n) :in-theory (e/d (ts-fl-count ts-fc-window-p ts-ft-ram-span-p ts-gw-clock-p ts-factor-clock-p)
    (ts-qn-bits-p ts-mp-env-at ts-fc-ready-p ts-launch-observe svex-eval nth))))))
(defthmd ts-fl-the-complete-physical-row-only-replaces-its-own-gate-cell
 (let* ((pre (ts-mp-state-at 58 pins prior)) (issue (nth 58 pins)) (divpins (ts-qn-window-pins issue digits terminal held store))
        (after (ts-mp-state-at 8 clips (ts-fy-preclip pins digits terminal held store prior))))
   (implies (and (booleanp gatep) (unsigned-byte-p 9 probe)
        (ts-fy-row-window-p row pins digits terminal held store clips prior) (ts-fy-entry-p row ram tape prior)
        (ts-fl-divider-pins-p divpins pre))
     (equal (ts-gw-word gatep probe after)
       (if (and gatep (equal probe row)) (loghead 40 (ts-fy-model-cell row ell pos ram tape)) (ts-gw-word gatep probe prior)))))
 :hints (("Goal" :cases ((equal gatep t) (equal probe row))
  :use ((:instance ts-fl-before-the-divider-both-arrays-are-framed (n 58))
        (:instance ts-ft-a-finite-span-of-nonwriters-preserves-every-feed-forward-row (n 58))
        (:instance ts-fl-every-divider-clock-preserves-both-arrays
            (pins (ts-qn-window-pins (nth 58 pins) digits terminal held store)) (prior (ts-mp-state-at 58 pins prior)))
        (:instance ts-fl-the-final-clipping-instruction-frames-the-up-array (n 8) (prior (ts-fy-preclip pins digits terminal held store prior)))
        (:instance ts-ft-a-finite-span-of-nonwriters-preserves-every-feed-forward-row (n 8) (gatep nil)
            (pins clips) (prior (ts-fy-preclip pins digits terminal held store prior)))
        ts-fy-at-the-divider-issue-the-actual-ports-represent-the-trained-operations
        (:instance ts-fd-feed-forward-division-and-clipping-write-the-model-integer
            (pc 82) (issue (nth 58 pins)) (prior (ts-mp-state-at 58 pins prior)))
        ts-fy-the-nine-fitted-instructions-write-the-trained-swiglu-activation-from-its-two-original-inputs)
   :in-theory (union-theories '(booleanp ts-fy-row-window-p ts-fy-preclip ts-mp-env-at (:e binary-+) (:e ts-fc-gate-bank-p)
        (:e member-equal) (:e booleanp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; One record contains the input prefix through the divider request, its digit and hold clocks, and the final store/clip clocks.
(defun ts-fz-row-p (row rec prior)
 (let ((pins (nth 0 rec)) (digits (nth 1 rec)) (terminal (nth 2 rec))
       (held (nth 3 rec)) (store (nth 4 rec)) (clips (nth 5 rec)))
   (and (ts-fy-row-window-p row pins digits terminal held store clips prior)
        (ts-fl-divider-pins-p (ts-qn-window-pins (nth 58 pins) digits terminal held store) (ts-mp-state-at 58 pins prior)))))
(defun ts-fz-row-out (rec prior)
 (ts-mp-state-at 8 (nth 5 rec) (ts-fy-preclip (nth 0 rec) (nth 1 rec) (nth 2 rec) (nth 3 rec) (nth 4 rec) prior)))
(local (defthmd ts-fz-one-row
 (implies (and (booleanp gatep) (unsigned-byte-p 9 probe)
               (ts-fz-row-p row rec prior) (ts-fy-entry-p row ram tape prior))
  (equal (ts-gw-word gatep probe (ts-fz-row-out rec prior))
    (if (and gatep (equal probe row)) (loghead 40 (ts-fy-model-cell row ell pos ram tape)) (ts-gw-word gatep probe prior))))
 :hints (("Goal" :use ((:instance ts-fl-the-complete-physical-row-only-replaces-its-own-gate-cell
            (pins (nth 0 rec)) (digits (nth 1 rec)) (terminal (nth 2 rec)) (held (nth 3 rec)) (store (nth 4 rec)) (clips (nth 5 rec))))
    :in-theory (union-theories '(ts-fz-row-p ts-fz-row-out) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fz-inputs-p (n row ram tape prior)
 (if (zp n) t (and (ts-fy-entry-p row ram tape prior) (ts-fz-inputs-p (1- n) (1+ row) ram tape prior))))
(local (defthmd ts-fz-the-original-input-pair-for-a-later-row-survives
 (implies (and (ts-fz-row-p row rec prior) (ts-fy-entry-p row ram tape prior) (unsigned-byte-p 9 later)
               (not (equal row later)) (ts-fy-entry-p later ram tape prior))
          (ts-fy-entry-p later ram tape (ts-fz-row-out rec prior)))
 :hints (("Goal" :use ((:instance ts-fz-one-row (probe later) (gatep nil)) (:instance ts-fz-one-row (probe later) (gatep t)))
    :in-theory (union-theories '(ts-fy-entry-p ts-fs-initial-p (:e booleanp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fz-index-bounds
 (implies (and (natp n) (not (zp n)) (natp base) (< row base) (<= (+ base n) 172))
  (and (unsigned-byte-p 9 base) (not (equal row base)) (< row (1+ base)) (natp (1+ base))
       (natp (1- n)) (equal (+ (1+ base) (1- n)) (+ base n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp zp)))))
(local (defthmd ts-fz-one-row-preserves-all-remaining-input-pairs
 (implies (and (natp n) (natp base) (< row base) (<= (+ base n) 172) (ts-fz-row-p row rec prior)
               (ts-fy-entry-p row ram tape prior) (ts-fz-inputs-p n base ram tape prior))
          (ts-fz-inputs-p n base ram tape (ts-fz-row-out rec prior)))
 :hints (("Goal" :induct (ts-fz-inputs-p n base ram tape prior)
         :in-theory (union-theories '((:induction ts-fz-inputs-p) ts-fz-inputs-p) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-fz-index-bounds (:instance ts-fz-the-original-input-pair-for-a-later-row-survives (later base)))
         :do-not '(preprocess) :do-not-induct t))))
(defun ts-fz-rows-p (n row records prior)
 (if (zp n) (endp records) (and (consp records) (ts-fz-row-p row (car records) prior)
        (ts-fz-rows-p (1- n) (1+ row) (cdr records) (ts-fz-row-out (car records) prior)))))
(defun ts-fz-finish (n records prior)
 (if (zp n) prior (ts-fz-finish (1- n) (cdr records) (ts-fz-row-out (car records) prior))))
(local (defthmd ts-fz-next-range
 (implies (and (natp row) (natp n) (not (zp n)) (<= (+ row n) 172))
  (and (natp (1+ row)) (natp (1- n)) (< row (1+ row)) (equal (+ (1+ row) (1- n)) (+ row n))
       (implies (and (unsigned-byte-p 9 probe) (< probe (+ row n)))
           (iff (<= row probe) (or (equal probe row) (<= (1+ row) probe))))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp zp)))))
(defthmd ts-fz-a-run-of-rows-computes-the-visited-trained-gates-and-retains-all-other-inputs
 (implies (and (natp n) (natp row) (<= (+ row n) 172) (ts-fz-rows-p n row records prior)
               (ts-fz-inputs-p n row ram tape prior) (booleanp gatep) (unsigned-byte-p 9 probe))
  (equal (ts-gw-word gatep probe (ts-fz-finish n records prior))
    (if (and gatep (<= row probe) (< probe (+ row n))) (loghead 40 (ts-fy-model-cell probe ell pos ram tape))
        (ts-gw-word gatep probe prior))))
 :hints (("Goal" :induct (ts-fz-rows-p n row records prior)
   :in-theory (union-theories '((:induction ts-fz-rows-p) ts-fz-rows-p ts-fz-finish ts-fz-inputs-p) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fz-next-range (:instance ts-fz-one-row (rec (car records)))
             (:instance ts-fz-one-row-preserves-all-remaining-input-pairs (rec (car records)) (n (1- n)) (base (1+ row))))
     :in-theory (union-theories '(ts-fz-rows-p ts-fz-inputs-p ts-fz-finish natp zp unsigned-byte-p integer-range-p (:e expt)
            acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::unicity-of-0 fix (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (e/d (ts-fz-rows-p ts-fz-finish natp zp) (ts-fz-row-out ts-fy-model-cell ts-gw-word)))))
(defthmd ts-fz-all-172-fitted-gate-outputs-equal-the-complete-trained-swiglu-block
 (implies (and (ts-fz-rows-p 172 0 records prior) (ts-fz-inputs-p 172 0 ram tape prior)
               (unsigned-byte-p 8 probe) (< probe 172))
   (let ((after (ts-fz-finish 172 records prior)))
    (and (equal (ts-gw-word t probe after) (loghead 40 (ts-fy-model-cell probe ell pos ram tape)))
         (equal (ts-gw-word nil probe after) (ts-gw-word nil probe prior)))))
 :hints (("Goal" :use ((:instance ts-fz-a-run-of-rows-computes-the-visited-trained-gates-and-retains-all-other-inputs (n 172) (row 0) (gatep t))
       (:instance ts-fz-a-run-of-rows-computes-the-visited-trained-gates-and-retains-all-other-inputs (n 172) (row 0) (gatep nil)))
      :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e booleanp) (:e natp) (:e expt)
       (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
