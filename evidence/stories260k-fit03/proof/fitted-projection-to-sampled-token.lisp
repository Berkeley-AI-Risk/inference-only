; Follow the last feed-forward projection, residual, normalization, vocabulary
; head and sampled commit on one run of the fitted temperature-one service.
(in-package "SV")
(include-book "fitted-projection-residual-composition" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defthmd ts-pe-a-matching-source-coordinate-is-signed
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (natp j) (< j (ts-pr-columns pc)))
  (signed-byte-p 16 (acl2::tp-read (list (ts-pr-input-bank pc) j) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance ts-src-input-vector-agrees-p-necc (probe j))
    (:instance bitops::signed-byte-p-of-logext (acl2::size1 16) (acl2::size 16) (acl2::i (ts-ac-source-word (ts-pair-gate-p pc) j prior))))
   :in-theory (union-theories '(ts-pair-source-agrees-p (:e posp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-pe-induct (n j)
 (if (zp n) j (ts-pe-induct (1- n) (1+ j)))))
(local (defthmd ts-pe-range
 (implies (and (posp n) (natp j) (<= (+ n j) limit))
   (and (natp (1- n)) (natp (1+ j)) (< j limit) (<= (+ (1- n) (1+ j)) limit)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-pe-source-vector-fits-the-model-width
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (natp n) (natp j) (<= (+ n j) (ts-pr-columns pc)))
  (acl2::s14-a16-source-span-p n j (ts-pr-input-bank pc) ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :induct (ts-pe-induct n j)
   :in-theory (union-theories '((:induction ts-pe-induct) acl2::s14-a16-source-span-p zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-pe-range (limit (ts-pr-columns pc))) ts-pe-a-matching-source-coordinate-is-signed)
   :in-theory (union-theories '(acl2::s14-a16-source-span-p zp posp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pe-matching-source-cells-establish-the-program-input-width
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (natp ell) (member-equal pc '(55 86)))
    (ts-pr-program-input-p pc ell ram tape))
 :hints (("Goal" :use ((:instance ts-pe-source-vector-fits-the-model-width (n (ts-pr-columns pc)) (j 0)))
    :in-theory (union-theories '(ts-pr-program-input-p ts-pr-columns (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defun ts-pe-start-block (pc) (if (equal pc 55) 24 39))
(defun ts-pe-end-block (pc) (if (equal pc 55) 27 42))
(local (defthmd ts-pe-both-plan-cuts
 (let ((layer (acl2::tp-layer ell pos)))
  (and (equal (take 27 layer) (append (take 24 layer) (acl2::tp-project :wo :att :out 64 64 512 ell pos)))
       (equal (take 42 layer) (append (take 39 layer) (acl2::tp-project :w2 :gate :out 64 172 512 ell pos)))))
 :hints (("Goal" :in-theory (enable acl2::tp-layer)))))
(defthmd ts-pe-output-projections-run-the-corresponding-three-blocks-of-the-original-layer
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state (ts-pe-start-block pc) ell pos ram rom tape)))
 (implies (member-equal pc '(55 86))
  (equal (ts-pr-program-output pc ell pos before tape) (acl2::s14-m1-layer-state (ts-pe-end-block pc) ell pos ram rom tape))))
 :hints (("Goal" :cases ((equal pc 55)) :use (ts-pe-both-plan-cuts
   (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
     (acl2::p (take 24 (acl2::tp-layer ell pos))) (acl2::q (acl2::tp-project :wo :att :out 64 64 512 ell pos))
     (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
   (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
     (acl2::p (take 39 (acl2::tp-layer ell pos))) (acl2::q (acl2::tp-project :w2 :gate :out 64 172 512 ell pos))
     (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-pr-program-output ts-pr-input-bank ts-pr-columns ts-pr-weights ts-pe-start-block ts-pe-end-block
     acl2::s14-m1-layer-state member-equal (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; The last feed-forward projection starts at reference block 39.
; Carry its physical RAM and cursor directly into the last layer and sampler.
(local (defthmd ts-pe-last-clear-site
 (implies (unsigned-byte-p 7 pos) (ts-mc-site-p (ts-wv-clear-pc 86) 0 0 4 pos pos))
 :hints (("Goal" :in-theory (enable ts-mc-site-p ts-wv-clear-pc)))))
(defthmd ts-pe-last-layer-projection-establishes-the-model-inputs-to-the-final-residual
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 39 4 pos ram rom tape))
        (model (acl2::s14-m1-layer-state 42 4 pos ram rom tape)) (cleared (ts-sscan-finish 64 zeros prior))
        (products (ts-wv-after 64 0 86 4 before tape rows cleared)) (scaled (ts-pr-after 64 scales products)))
 (implies (and (unsigned-byte-p 7 pos) (ts-src-input-vector-agrees-p 86 prior before tape)
       (ts-ref-x-ram-agrees-p prior before tape) (ts-fp-safe-p prior)
       (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 84 zeros prior) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products))
   (and (ts-ref-x-ram-agrees-p scaled model tape) (ts-pv-output-agrees-p scaled model tape)
        (ts-pc-aligned-p 88 0 0 4 pos pos (ts-qn-env next scaled)))))
 :hints (("Goal" :use (ts-pe-last-clear-site
    (:instance ts-pe-matching-source-cells-establish-the-program-input-width (pc 86) (ell 4)
       (ram (acl2::s14-m1-layer-state 39 4 pos ram (acl2::stories260k-fixed-rom) tape)))
    (:instance ts-px-both-residual-input-banks-match-at-the-end-of-the-trained-projection
       (pc 86) (ell 4) (limit pos) (clears zeros) (ram (acl2::s14-m1-layer-state 39 4 pos ram (acl2::stories260k-fixed-rom) tape)))
    (:instance ts-pe-output-projections-run-the-corresponding-three-blocks-of-the-original-layer (pc 86) (ell 4)))
  :in-theory (union-theories '((:e ts-wv-clear-pc) (:e ts-pe-start-block) (:e ts-pe-end-block)
      (:e member-equal) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-pe-the-final-trained-output-projection-through-sampling-commits-the-reference-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 39 4 pos ram rom tape))
        (cleared (ts-sscan-finish 64 zeros prior)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-src-input-vector-agrees-p 86 prior before tape)
     (ts-ref-x-ram-agrees-p prior before tape) (ts-fp-safe-p prior)
     (ts-mc-aligned-p 84 0 0 0 4 pos pos
        (ts-qn-env (ts-ms-pin zeros (ts-ms-row-pin rows (ts-sc-pin scales (ts-pc-next-pin records (nth 0 clear))))) prior))
     (ts-ms-live 64 84 zeros prior) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-pe-last-layer-projection-establishes-the-model-inputs-to-the-final-residual
          (next (ts-pc-next-pin records (nth 0 clear))))
       (:instance ts-pc-the-last-trained-residual-through-sampling-commits-the-reference-token
          (prior (ts-pr-after 64 scales (ts-wv-after 64 0 86 4
                     (acl2::s14-m1-layer-state 39 4 pos ram (acl2::stories260k-fixed-rom) tape) tape rows (ts-sscan-finish 64 zeros prior))))))
      :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
