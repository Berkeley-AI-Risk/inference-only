; Join all 64 fitted normalization writes to the executable attention or feed-forward layer state and the fifth-layer sampled commit.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-ram-write" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-midframe-den (ram tape)
 (let ((xs (acl2::s14-rms-input-sequence 0 64 ram (acl2::stories260k-fixed-rom) tape)))
   (acl2::s14-m1-op :isqrt (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256) 0 0)))
(defun ts-midframe-program (base ell pos ram tape)
 (acl2::tp-run-plan (acl2::tp-rms (ts-layer-gain-role base) :x 64 ell pos) ram (acl2::stories260k-fixed-rom) tape))
(defun ts-midframe-program-value (base ell pos row ram tape)
 (acl2::tp-read (list :n row) (ts-midframe-program base ell pos ram tape) (acl2::stories260k-fixed-rom) tape))
(local (defthmd ts-midframe-div
 (equal (acl2::tp-value :div (list (list :immediate n) (list :immediate d))) (acl2::s14-m1-op :div n d 0))
 :hints (("Goal" :in-theory (enable acl2::tp-value acl2::s14-m1-op)))))
(local (defthmd ts-midframe-sat
 (equal (acl2::tp-value :sat (list (list :a x))) (acl2::s14-m1-op :sat x 0 0))
 :hints (("Goal" :in-theory (enable acl2::tp-value acl2::s14-m1-op)))))
(local (defthmd ts-midframe-num
 (equal (acl2::s14-rms-gained-numerator x weight) (* (* x weight) 512))
 :hints (("Goal" :in-theory (enable acl2::s14-rms-gained-numerator acl2::s14-m1-op acl2::tp-value)))))
(defthmd ts-midframe-the-programs-attention-and-feed-forward-normalization-return-the-trained-word
 (let ((den (ts-midframe-den ram tape)) (v (ts-midframe-program-value base ell pos row ram tape)))
   (implies (and (natp ell) (unsigned-byte-p 6 row))
    (and (posp den) (signed-byte-p 16 v)
      (equal (ts-midclip-reference-word base ell row ram tape den) (loghead 16 v)))))
 :hints (("Goal" :use ((:instance acl2::s14-real-rms-program-computes-64-a16-coordinates-with-positive-divisor
    (acl2::q row) (acl2::gain (ts-layer-gain-role base)) (acl2::ell ell) (acl2::pos pos)
    (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-midframe-den ts-midframe-program-value ts-midframe-program ts-midclip-reference-word
       ts-middiv-scaled ts-layer-gain-address acl2::s14-rms-gained-coordinate acl2::s14-rms-gained-word acl2::s14-saturated-ratio
       ts-midframe-div ts-midframe-sat ts-midframe-num unsigned-byte-p integer-range-p natp (:e expt) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; A row groups consecutive input-pin samples by the operations that consume them.
; The quotient history records the divider launch, iterations, terminal, hold and store.
(defun ts-midframe-prep (record)
 (ts-midclip-preparation-pins (nth 0 record) (nth 1 record) (nth 2 record) (nth 3 record) (nth 4 record)))
(defun ts-midframe-pins (record) (append (ts-midframe-prep record) (nth 5 record)))
(defun ts-midframe-row-p (record base ell row ram tape prior)
 (let* ((pins (nth 0 record)) (clip (nth 5 record)) (prep (ts-midframe-prep record))
        (before (ts-row-replay prep prior)) (den (ts-mp-at 0 (ts-mp-den t nil))))
  (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior)
       (ts-ref-x-ram-agrees-p prior ram tape) (ts-midseq-row-prefix-p base pins prior)
       (equal den (ts-midframe-den ram tape)) (unsigned-byte-p 47 den)
       (ts-middiv-window-p (+ 2 base) (nth 18 pins) (nth 1 record) (nth 2 record) (nth 3 record)
                           (nth 4 record) (ts-mp-state-at 18 pins prior))
       (ts-midclip-clocks-p (+ 3 base) 0 clip before) (ts-midclip-address-history-p row clip before)
       (ts-midclip-preparation-history-p prep prior))))
(defthmd ts-midframe-each-physical-row-writes-its-executable-program-coordinate-and-preserves-the-others
 (implies (and (natp ell) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe)
               (ts-midframe-row-p record base ell row ram tape prior))
  (equal (ts-head-activation-column-word probe (ts-row-replay (ts-midframe-pins record) prior))
     (if (equal probe row) (loghead 16 (ts-midframe-program-value base ell pos row ram tape))
                            (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :use (ts-midframe-the-programs-attention-and-feed-forward-normalization-return-the-trained-word
      (:instance ts-midclip-one-layer-normalization-row-writes-the-executable-trained-result-to-activation-ram
         (pins (nth 0 record)) (digits (nth 1 record)) (terminal (nth 2 record)) (held (nth 3 record))
         (store (nth 4 record)) (clip (nth 5 record))))
   :in-theory (union-theories '(ts-midframe-row-p ts-midframe-pins ts-midframe-prep) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-midframe-history-p (n row records base ell ram tape prior)
 (if (zp n) (endp records)
    (and (consp records) (ts-midframe-row-p (car records) base ell row ram tape prior)
       (ts-midframe-history-p (1- n) (1+ row) (cdr records) base ell ram tape
          (ts-row-replay (ts-midframe-pins (car records)) prior)))))
(defun ts-midframe-history-pins (records)
 (if (atom records) nil (append (ts-midframe-pins (car records)) (ts-midframe-history-pins (cdr records)))))
(local (defun ts-midframe-induct (n row records prior)
 (if (zp n) (list row prior) (ts-midframe-induct (1- n) (1+ row) (cdr records)
                          (ts-row-replay (ts-midframe-pins (car records)) prior)))))
(local (defthmd ts-midframe-index
 (implies (and (natp row) (posp n) (<= (+ row n) 64) (unsigned-byte-p 6 probe))
   (and (unsigned-byte-p 6 row) (natp (1+ row)) (natp (1- n)) (equal (+ (1+ row) (1- n)) (+ row n))
        (< row (+ row n)) (equal (< probe (1+ row)) (or (< probe row) (equal probe row)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))

(defthmd ts-midframe-a-sweep-writes-the-executable-layer-normalization-on-exactly-its-rows
 (implies (and (natp n) (natp row) (<= (+ row n) 64) (natp ell) (unsigned-byte-p 6 probe)
               (ts-midframe-history-p n row records base ell ram tape prior))
  (equal (ts-head-activation-column-word probe (ts-row-replay (ts-midframe-history-pins records) prior))
    (if (and (<= row probe) (< probe (+ row n))) (loghead 16 (ts-midframe-program-value base ell pos probe ram tape))
      (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :induct (ts-midframe-induct n row records prior)
   :in-theory (union-theories '((:induction ts-midframe-induct) ts-midframe-induct) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-midframe-index
    (:instance ts-midframe-each-physical-row-writes-its-executable-program-coordinate-and-preserves-the-others (record (car records))))
   :cases ((equal probe row))
   :in-theory (union-theories '(ts-midframe-history-p ts-midframe-history-pins ts-head-logit-replay-of-appended-history unsigned-byte-p integer-range-p (:e expt) posp natp zp atom endp)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-midframe-history-p ts-midframe-history-pins ts-row-replay posp natp zp atom endp
     acl2::unicity-of-0 fix (:e zp) (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory)))))

(local (fgl::def-fgl-thm ts-midframe-a16
 (implies (signed-byte-p 16 value)
  (and (unsigned-byte-p 16 (loghead 16 value)) (equal (logext 16 (loghead 16 value)) value)))
 :rule-classes nil))
(defthmd ts-midframe-the-sixty-four-written-normalization-words-are-the-executable-programs-signed-activations
 (let* ((frame (ts-row-replay (ts-midframe-history-pins records) prior)) (word (ts-head-activation-column-word probe frame)))
 (implies (and (natp ell) (unsigned-byte-p 6 probe) (ts-midframe-history-p 64 0 records base ell ram tape prior))
   (and (unsigned-byte-p 16 word) (equal (logext 16 word) (ts-midframe-program-value base ell pos probe ram tape)))))
 :hints (("Goal" :use ((:instance ts-midframe-a-sweep-writes-the-executable-layer-normalization-on-exactly-its-rows (n 64) (row 0))
     (:instance ts-midframe-the-programs-attention-and-feed-forward-normalization-return-the-trained-word (row probe))
     (:instance ts-midframe-a16 (value (ts-midframe-program-value base ell pos probe ram tape))))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midframe-the-attention-and-feed-forward-sweeps-establish-the-reference-frame-required-by-the-matrices
 (let ((frame (ts-row-replay (ts-midframe-history-pins records) prior)))
  (implies (and (natp ell) (ts-midframe-history-p 64 0 records base ell ram tape prior))
    (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-midframe-program base ell pos ram tape) tape)))
 :hints (("Goal" :use ((:instance ts-midframe-the-sixty-four-written-normalization-words-are-the-executable-programs-signed-activations
     (probe (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-row-replay (ts-midframe-history-pins records) prior)
             (ts-midframe-program base ell pos ram tape) tape))))
   :in-theory (union-theories '(ts-head-logit-frame-realizes-reference-normalization-p ts-midframe-program-value) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midframe-real-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 32 plan) (append (take 28 plan) (acl2::tp-rms :fn :x 64 ell pos)))))))
(local (defthmd ts-midframe-layer-cuts
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-midframe-program 63 ell pos (ts-fj-layer-state 28 ell pos ram tape) tape) (ts-fj-layer-state 32 ell pos ram tape)))
 :hints (("Goal" :in-theory (e/d (ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-midframe-real-plan-cuts
      acl2::s14-splitting-a-reference-plan-preserves-execution)
       (acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))
(defthmd ts-midframe-the-two-normalizations-deliver-the-matrix-inputs-at-the-real-layer-boundaries
 (let ((frame (ts-row-replay (ts-midframe-history-pins records) prior)))
  (implies (natp ell)
   (and (implies (ts-midframe-history-p 64 0 records 6 ell ram tape prior)
         (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-fj-layer-state 4 ell pos ram tape) tape))
        (implies (ts-midframe-history-p 64 0 records 63 ell (ts-fj-layer-state 28 ell pos ram tape) tape prior)
         (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-fj-layer-state 32 ell pos ram tape) tape)))))
 :hints (("Goal" :use ((:instance ts-midframe-the-attention-and-feed-forward-sweeps-establish-the-reference-frame-required-by-the-matrices (base 6))
  (:instance ts-midframe-the-attention-and-feed-forward-sweeps-establish-the-reference-frame-required-by-the-matrices
      (base 63) (ram (ts-fj-layer-state 28 ell pos ram tape))))
  :in-theory (union-theories '(ts-midframe-layer-cuts) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midframe-the-trained-fifth-layer-normalization-through-sampling-commits-the-executable-token
 (let* ((prior (ts-row-replay (ts-midframe-history-pins norm-rows) entry))
        (rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-midframe-history-p 64 0 norm-rows 63 4 (ts-fj-layer-state 28 4 pos ram tape) tape entry) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-midframe-the-two-normalizations-deliver-the-matrix-inputs-at-the-real-layer-boundaries
        (records norm-rows) (prior entry) (ell 4))
    (:instance ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token
        (prior (ts-row-replay (ts-midframe-history-pins norm-rows) entry))))
   :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
