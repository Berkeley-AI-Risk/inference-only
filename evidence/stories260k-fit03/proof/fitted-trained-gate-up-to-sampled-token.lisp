; Join both physical feed-forward projections to the five-layer computation and the actual temperature-one token commit.
(in-package "SV")
(include-book "fitted-trained-gate-up-projections" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Each projection changes its output vector and scratch scalars in the reference program.
(local (defthmd ts-ff-plan-other-banks
 (implies (and (member-equal pc '(68 72)) (member-equal bank '(:n :x :gate)) (not (equal bank (ts-fq-output-bank pc))))
  (acl2::s14-plan-does-not-write-bank
     (acl2::tp-project (ts-wr-role pc) :n (ts-fq-output-bank pc) 172 64 512 ell pos) bank))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (enable ts-fq-output-bank acl2::s14-plan-does-not-write-bank
             acl2::s14-body-does-not-write-bank acl2::tp-project acl2::tp-block member-equal)))))
(local (defthmd ts-ff-reference-frame
 (implies (and (member-equal pc '(68 72)) (member-equal bank '(:n :x :gate)) (not (equal bank (ts-fq-output-bank pc))))
  (equal (acl2::tp-read (list bank column) (ts-fq-model-output pc ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
         (acl2::tp-read (list bank column) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use (ts-ff-plan-other-banks (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
         (acl2::addr (list bank column)) (acl2::plan (acl2::tp-project (ts-wr-role pc) :n (ts-fq-output-bank pc) 172 64 512 ell pos))
         (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::ram ram) (acl2::tape tape)))
  :in-theory (union-theories '(ts-fq-model-output member-equal car-cons cdr-cons endp (:e car) (:e cdr) (:e consp)
       (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ff-pass-p (pc ell rec prior) (ts-ff-project-p pc ell (nth 0 rec) (nth 1 rec) (nth 2 rec) prior))
(defun ts-ff-pass-after (rec prior) (ts-ff-project-after (nth 0 rec) (nth 1 rec) (nth 2 rec) prior))
(local (defthmd ts-ff-pass-cells
 (let ((after (ts-ff-pass-after rec prior)) (opposite (not (equal pc 68))))
 (implies (and (ts-ff-pass-p pc ell rec prior) (natp ell) (unsigned-byte-p 9 probe) (< probe 172)
               (unsigned-byte-p 6 column) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (and (equal (ts-gw-word (equal pc 68) probe after) (loghead 40 (ts-ff-bank-value pc ell pos probe ram tape)))
        (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
        (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior)))))
 :hints (("Goal" :use ((:instance ts-ff-each-complete-projection-installs-the-trained-output-and-preserves-its-original-inputs
            (clears (nth 0 rec)) (rows (nth 1 rec)) (scales (nth 2 rec))))
    :in-theory (union-theories '(ts-ff-pass-p ts-ff-pass-after) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-projection-preserves-the-matching-normalized-vector
 (let ((after (ts-ff-pass-after rec prior)) (out (ts-fq-model-output pc ell pos ram tape)))
 (implies (and (member-equal pc '(68 72)) (ts-ff-pass-p pc ell rec prior) (natp ell)
             (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
    (ts-head-logit-frame-realizes-reference-normalization-p after out tape)))
 :hints (("Goal" :use (
  (:instance ts-ff-pass-cells (probe 0) (column (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-ff-pass-after rec prior) (ts-fq-model-output pc ell pos ram tape) tape)))
  (:instance ts-ff-reference-frame (bank :n) (column (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-ff-pass-after rec prior) (ts-fq-model-output pc ell pos ram tape) tape)))
  (:instance ts-head-logit-frame-realizes-reference-normalization-p-necc (normalized ram) (frame prior)
      (column (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-ff-pass-after rec prior) (ts-fq-model-output pc ell pos ram tape) tape))))
   :expand ((:free (r) (ts-head-logit-frame-realizes-reference-normalization-p (ts-ff-pass-after rec prior) r tape)))
   :in-theory (union-theories '(ts-fq-output-bank (:e unsigned-byte-p) (:e member-equal) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-projection-preserves-the-matching-residual
 (let ((after (ts-ff-pass-after rec prior)) (out (ts-fq-model-output pc ell pos ram tape)))
 (implies (and (member-equal pc '(68 72)) (ts-ff-pass-p pc ell rec prior) (natp ell)
             (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape) (ts-ref-x-ram-agrees-p prior ram tape))
    (ts-ref-x-ram-agrees-p after out tape)))
 :hints (("Goal" :use (
  (:instance ts-ff-pass-cells (probe 0) (column (ts-ref-x-ram-agrees-p-witness (ts-ff-pass-after rec prior) (ts-fq-model-output pc ell pos ram tape) tape)))
  (:instance ts-ff-reference-frame (bank :x) (column (ts-ref-x-ram-agrees-p-witness (ts-ff-pass-after rec prior) (ts-fq-model-output pc ell pos ram tape) tape)))
  (:instance ts-ref-x-ram-agrees-p-necc (probe (ts-ref-x-ram-agrees-p-witness (ts-ff-pass-after rec prior) (ts-fq-model-output pc ell pos ram tape) tape))))
   :expand ((:free (r) (ts-ref-x-ram-agrees-p (ts-ff-pass-after rec prior) r tape)))
   :in-theory (union-theories '(ts-fq-output-bank (:e unsigned-byte-p) (:e member-equal) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-reference-stages
 (let ((a (ts-fj-layer-state 32 ell pos ram tape)) (b (ts-fj-layer-state 35 ell pos ram tape)))
 (and (equal (ts-fq-model-output 68 ell pos a tape) b)
      (equal (ts-fq-model-output 72 ell pos b tape) (ts-fj-layer-state 38 ell pos ram tape))))
 :hints (("Goal" :use ((:instance acl2::s14-feedforward-projections-and-gate-execute-in-order
           (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
      :in-theory (union-theories '(ts-fq-model-output ts-fj-layer-state ts-fq-output-bank ts-wr-role (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ff-probe-is-natural (implies (unsigned-byte-p 9 row) (natp row))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-ff-pair-index
 (implies (and (natp row) (posp n) (<= (+ n row) 172))
  (and (unsigned-byte-p 9 row) (< row 172) (natp (1+ row)) (natp (1- n)) (<= (+ (1- n) (1+ row)) 172)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(defun ts-ff-both-passes-p (ell w1 w3 prior)
 (and (ts-ff-pass-p 68 ell w1 prior) (ts-ff-pass-p 72 ell w3 (ts-ff-pass-after w1 prior))))
(defun ts-ff-after-both (w1 w3 prior) (ts-ff-pass-after w3 (ts-ff-pass-after w1 prior)))
(local (defthmd ts-ff-gate-projection-gives-the-up-projection-its-original-input
 (implies (and (natp ell) (ts-ff-both-passes-p ell w1 w3 prior)
   (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-fj-layer-state 32 ell pos ram tape) tape))
  (ts-head-logit-frame-realizes-reference-normalization-p (ts-ff-pass-after w1 prior) (ts-fj-layer-state 35 ell pos ram tape) tape))
 :hints (("Goal" :use ((:instance ts-ff-projection-preserves-the-matching-normalized-vector
       (pc 68) (rec w1) (ram (ts-fj-layer-state 32 ell pos ram tape))))
    :in-theory (union-theories '(ts-ff-reference-stages ts-ff-both-passes-p (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-gate-is-still-visible-after-the-reference-up-projection
 (equal (ts-fy-input t row (ts-fj-layer-state 38 ell pos ram tape) tape)
        (ts-ff-bank-value 68 ell pos row (ts-fj-layer-state 32 ell pos ram tape) tape))
 :hints (("Goal" :use ((:instance ts-ff-reference-frame (pc 72) (bank :gate) (column row) (ram (ts-fj-layer-state 35 ell pos ram tape))))
     :in-theory (union-theories '(ts-ff-bank-value ts-fy-input ts-fq-output-bank ts-ff-reference-stages
           (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-reference-pair-is-signed
 (let ((m (ts-fj-layer-state 38 ell pos ram tape)))
 (implies (and (natp ell) (natp row) (< row 172))
   (and (signed-byte-p 16 (ts-fy-input t row m tape)) (signed-byte-p 16 (ts-fy-input nil row m tape)))))
 :hints (("Goal" :use ((:instance acl2::s14-actual-swiglu-inputs-are-a16-after-both-projections
        (acl2::i row) (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-fj-layer-state ts-fy-input (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-form-pair
 (let ((g (ts-fy-input t row r tape)) (u (ts-fy-input nil row r tape)))
 (implies (and (signed-byte-p 16 g) (signed-byte-p 16 u) (equal (ts-gw-word t row st) (loghead 40 g))
         (equal (ts-gw-word nil row st) (loghead 40 u)))
   (ts-fy-entry-p row r tape st)))
 :hints (("Goal" :in-theory (union-theories '(ts-fy-entry-p ts-fs-initial-p bitops::unsigned-byte-p-of-loghead
     (:e nfix) (:e natp) (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-one-activation-input-pair
 (let ((ram38 (ts-fj-layer-state 38 ell pos ram tape)) (after (ts-ff-after-both w1 w3 prior)))
 (implies (and (natp ell) (unsigned-byte-p 9 row) (< row 172) (ts-ff-both-passes-p ell w1 w3 prior)
      (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-fj-layer-state 32 ell pos ram tape) tape))
    (ts-fy-entry-p row ram38 tape after)))
 :hints (("Goal" :use (ts-ff-gate-projection-gives-the-up-projection-its-original-input
      ts-ff-gate-is-still-visible-after-the-reference-up-projection
      (:instance ts-ff-pass-cells (pc 68) (rec w1) (column 0) (probe row) (ram (ts-fj-layer-state 32 ell pos ram tape)))
      (:instance ts-ff-pass-cells (pc 72) (rec w3) (column 0) (probe row) (prior (ts-ff-pass-after w1 prior)) (ram (ts-fj-layer-state 35 ell pos ram tape)))
      ts-ff-reference-pair-is-signed
      (:instance ts-ff-form-pair (r (ts-fj-layer-state 38 ell pos ram tape)) (st (ts-ff-after-both w1 w3 prior)))
      ts-ff-probe-is-natural)
   :in-theory (union-theories '(ts-ff-both-passes-p ts-ff-after-both ts-fy-input
        ts-ff-bank-value ts-fq-output-bank ts-ff-reference-stages
        (:e nfix) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-ff-count-pairs (n row) (if (zp n) row (ts-ff-count-pairs (1- n) (1+ row)))))
(local (defthmd ts-ff-input-pair-span
 (implies (and (natp ell) (natp n) (natp row) (<= (+ n row) 172) (ts-ff-both-passes-p ell w1 w3 prior)
      (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-fj-layer-state 32 ell pos ram tape) tape))
    (ts-fz-inputs-p n row (ts-fj-layer-state 38 ell pos ram tape) tape (ts-ff-after-both w1 w3 prior)))
 :hints (("Goal" :induct (ts-ff-count-pairs n row)
       :in-theory (union-theories '((:induction ts-ff-count-pairs) ts-fz-inputs-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ff-one-activation-input-pair ts-ff-pair-index)
    :in-theory (union-theories '(ts-fz-inputs-p natp zp posp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual
 (let ((ram32 (ts-fj-layer-state 32 ell pos ram tape)) (ram38 (ts-fj-layer-state 38 ell pos ram tape))
       (after (ts-ff-after-both w1 w3 prior)))
 (implies (and (natp ell) (ts-ff-both-passes-p ell w1 w3 prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior ram32 tape) (ts-ref-x-ram-agrees-p prior ram32 tape))
    (and (ts-fz-inputs-p 172 0 ram38 tape after) (ts-ref-x-ram-agrees-p after ram38 tape))))
 :hints (("Goal" :use ((:instance ts-ff-input-pair-span (n 172) (row 0))
      ts-ff-gate-projection-gives-the-up-projection-its-original-input
      (:instance ts-ff-projection-preserves-the-matching-residual (pc 68) (rec w1) (ram (ts-fj-layer-state 32 ell pos ram tape)))
      (:instance ts-ff-projection-preserves-the-matching-residual (pc 72) (rec w3) (ram (ts-fj-layer-state 35 ell pos ram tape))
         (prior (ts-ff-pass-after w1 prior))))
    :in-theory (union-theories '(ts-ff-both-passes-p ts-ff-after-both ts-ff-reference-stages (:e natp) (:e binary-+) (:e <)
        (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ff-the-fifth-layer-gate-and-up-projections-through-sampling-commit-the-trained-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activation-entry (ts-ff-after-both w1 w3 prior))
        (before (ts-fj-layer-state 39 4 pos ram tape)) (activated (ts-mp-state-at 33024 pins activation-entry))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-ff-both-passes-p 4 w1 w3 prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-fi-entry-p 0 4 pos pos pins activation-entry) (ts-nc-live-window-p 33024 pins activation-entry)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual (ell 4))
      (:instance ts-fi-the-fifth-layer-activation-on-one-trace-through-sampling-commits-the-trained-token (prior (ts-ff-after-both w1 w3 prior))))
    :in-theory (union-theories '((:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
