; From the actual contiguous scan and square root, establish the trained normalization data and trace all 269072 clocks into the fifth-layer activation.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-entry-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-midhist-tick-order
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n))))))
(local (defun ts-midhist-tick-induct (n k i)
 (if (or (zp n) (zp i)) k (ts-midhist-tick-induct (1- n) (1+ k) (1- i)))))
(local (defthmd ts-midhist-tick-at
 (implies (and (natp k) (natp n) (natp i) (< i n))
    (equal (nth i (ts-fb-ticks n k pins)) (nth (+ k i) pins)))
 :hints (("Goal" :induct (ts-midhist-tick-induct n k i)
       :expand ((ts-fb-ticks n k pins) (:free (v vs) (nth i (cons v vs))))
       :in-theory (e/d (ts-midhist-tick-induct ts-midhist-tick-order natp zp) (nth ts-fb-ticks))))))
(local (defthmd ts-midhist-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))
(local (defthmd ts-midhist-tick-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-midhist-tick-range
 (implies (and (natp k) (natp n) (posp i) (<= i n))
    (and (< (1- i) n) (natp (1- i)) (natp (+ k (1- i))) (equal (1+ (+ k (1- i))) (+ k i))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defun ts-midhist-count (i) (if (zp i) 0 (1+ (ts-midhist-count (1- i))))))
(local (defthmd ts-midhist-tick-state
 (implies (and (natp k) (natp n) (natp i) (<= i n))
  (equal (ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k i) pins prior)))
 :hints (("Goal" :induct (ts-midhist-count i) :in-theory (union-theories '((:induction ts-midhist-count) ts-mp-state-at zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-midhist-tick-range)
     :expand ((ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
     :in-theory (union-theories '(ts-midhist-tick-at ts-midhist-tick-next natp zp posp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp fix acl2::commutativity-of-+ acl2::unicity-of-0 (:e zp))
                                    (theory 'minimal-theory))))))
(local (defthmd ts-midhist-tick-env
 (implies (and (natp k) (natp n) (natp i) (< i n))
  (equal (ts-mp-env-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (+ k i) pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-midhist-tick-state ts-midhist-tick-at ts-mp-env-at natp) (theory 'minimal-theory))))))
(local (defthmd ts-midhist-prefix-live
 (implies (and (natp k) (natp n) (natp i) (<= i n) (ts-nc-live-window-p (+ k n) pins prior))
   (ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-midhist-count i) :in-theory (union-theories '((:induction ts-midhist-count) ts-nc-live-window-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midhist-tick-range
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (+ k (1- i))) (n (+ k n))))
    :expand ((ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
    :in-theory (union-theories '(ts-midhist-tick-env ts-midhist-tick-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midhist-live-interval
 (implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
  (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
  :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ts-clearing-clock-pins-p endp natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midhist-tick-order (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ k n)) (i k)))
    :expand ((ts-fb-ticks n k pins) (:free (p ps) (ts-clearing-clock-pins-p (cons p ps) (ts-mp-state-at k pins prior))))
    :in-theory (union-theories '(ts-midhist-tick-next ts-qn-bits-p ts-qn-env ts-mp-env-at car-cons cdr-cons endp natp posp zp (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-fb-ticks ts-clearing-clock-pins-p natp zp (:e zp) (:e endp)) (theory 'minimal-theory))))))


(defun ts-midhist-scan-rows (n k pins)
 (if (zp n) nil (cons (ts-fb-ticks 8 k pins) (ts-midhist-scan-rows (1- n) (+ 8 k) pins))))
(local (defun ts-midhist-scan-induct (n k)
 (if (zp n) k (ts-midhist-scan-induct (1- n) (+ 8 k)))))
(local (defthmd ts-midhist-count-clocks
 (implies (and (posp n) (natp k))
   (and (natp (+ 8 k)) (natp (1- n)) (natp (+ k (* 8 n))) (<= (+ k 8) (+ k (* 8 n)))
      (equal (+ (+ 8 k) (* 8 (1- n))) (+ k (* 8 n)))))))
(defthmd ts-midhist-the-square-scan-records-are-the-original-ordered-eight-clock-rows
 (let ((rows (ts-midhist-scan-rows n k pins)) (start (ts-mp-state-at k pins prior)))
  (implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k (* 8 n)) pins prior))
   (and (ts-nc-live-rows n rows start)
        (equal (ts-sscan-finish n rows start) (ts-mp-state-at (+ k (* 8 n)) pins prior)))))
 :hints (("Goal" :induct (ts-midhist-scan-induct n k) :in-theory (union-theories '((:induction ts-midhist-scan-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midhist-count-clocks (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (+ 8 k)) (n (+ k (* 8 n))))
       (:instance ts-midhist-prefix-live (n 8) (i 8)) (:instance ts-midhist-tick-state (n 8) (i 8)))
    :expand ((ts-midhist-scan-rows n k pins))
    :in-theory (union-theories '(ts-nc-live-rows ts-sscan-finish ts-midhist-length natp zp posp car-cons cdr-cons endp
       acl2::commutativity-of-+ (:e natp) (:e <) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-nc-live-rows ts-midhist-scan-rows ts-sscan-finish natp zp
      acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e zp) (:e endp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))


(local (defthmd ts-midhist-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-midhist-root-layout
 (equal (ts-rad-window-pins (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins))
        (ts-fb-ticks 128 528 pins))
 :hints (("Goal" :use ((:instance ts-midhist-join (a 101) (b 1) (k 554)) (:instance ts-midhist-join (a 22) (b 103) (k 531)))
    :expand ((ts-fb-ticks 128 528 pins) (ts-fb-ticks 127 529 pins) (ts-fb-ticks 126 530 pins)
          (ts-fb-ticks 103 553 pins) (ts-fb-ticks 1 655 pins) (ts-fb-ticks 0 656 pins))
    :in-theory (union-theories '(ts-rad-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midhist-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-midhist-entry-site
 (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior))
   (and (ts-nc-site-p pc 0 ell pos limit) (member-equal pc '(2 59 90))
      (ts-nc-aligned-p pc 0 0 ell pos limit (ts-mp-env-at 0 pins prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-midrms-aligned-p ts-midrms-coordinate ts-nc-site-p ts-nc-aligned-p
      ts-mp-env-at ts-midhist-zero member-equal car-cons cdr-cons (:e member-equal) (:e unsigned-byte-p) (:e integerp) (:e <)
      (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midhist-clear-to-root
 (let ((clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins)))
  (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 656 pins prior))
    (and (ts-nc-entry-p pc ell pos limit clear chunks scale prior)
         (equal (ts-clear-root-entry clear chunks scale prior) (ts-mp-state-at 528 pins prior))
         (equal (ts-mp-env-at 2 clear prior) (ts-mp-env-at 2 pins prior)))))
 :hints (("Goal" :use (ts-midhist-entry-site (:instance ts-midhist-the-square-scan-records-are-the-original-ordered-eight-clock-rows (k 8) (n 64))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 8))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 520))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 528))
     (:instance ts-midhist-prefix-live (k 0) (n 8) (i 8)) (:instance ts-midhist-tick-state (k 0) (n 8) (i 8))
     (:instance ts-midhist-prefix-live (k 520) (n 8) (i 8)) (:instance ts-midhist-tick-state (k 520) (n 8) (i 8))
     (:instance ts-midhist-tick-env (k 0) (n 8) (i 0)) (:instance ts-midhist-tick-env (k 0) (n 8) (i 2)))
    :in-theory (union-theories '(ts-nc-entry-p ts-clear-root-entry ts-clear-scan-end ts-midhist-zero ts-midhist-length
       (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midhist-the-contiguous-656-clock-prefix-delivers-the-original-trained-activation-vector-and-rms-divisor
 (let ((after (ts-mp-state-at 656 pins prior)))
 (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
        (ts-nc-live-window-p 656 pins prior) (ts-ref-x-ram-agrees-p prior ram tape)
        (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
    (and (ts-midkeep-inputs-p ram tape after) (posp (ts-ret-den-value after)))))
 :hints (("Goal" :use (ts-midhist-clear-to-root (:instance ts-midhist-live-interval (n 128) (k 528))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 128) (k 528))
     (:instance ts-midkeep-the-physical-layer-root-establishes-the-original-vector-and-program-divisor
       (clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins)) (read (nth 528 pins)) (hold (nth 529 pins)) (issue (nth 530 pins))
       (digits (ts-fb-ticks 22 531 pins)) (terminal (nth 553 pins)) (held (ts-fb-ticks 101 554 pins)) (store (nth 655 pins)))
     (:instance ts-midframe-the-programs-attention-and-feed-forward-normalization-return-the-trained-word (base (+ 4 pc)) (row 0)))
   :in-theory (union-theories '(ts-midhist-root-layout ts-midrms-domain ts-midkeep-root-window-p ts-midkeep-inputs-p ts-join-after-root
      ts-midhist-length unsigned-byte-p integer-range-p natp (:e expt) (:e integerp) (:e <) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midhist-root-on-the-original-history
 (let ((clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins)))
  (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
                (ts-nc-live-window-p 656 pins prior)
                (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
    (and (ts-midkeep-root-window-p pc ell pos limit clear chunks scale (nth 528 pins) (nth 529 pins) (nth 530 pins)
              (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins) prior)
         (equal (ts-join-after-root clear chunks scale (ts-rad-window-pins (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins) (ts-fb-ticks 101 554 pins) (nth 655 pins)) prior) (ts-mp-state-at 656 pins prior)))))
 :hints (("Goal" :use (ts-midhist-clear-to-root (:instance ts-midhist-live-interval (n 128) (k 528))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 128) (k 528)))
   :in-theory (union-theories '(ts-midrms-domain ts-midhist-root-layout ts-midkeep-root-window-p ts-join-after-root ts-midhist-length
       (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual
 (let ((after (ts-mp-state-at 10384 pins prior)) (model (ts-midframe-program (+ 4 pc) ell pos ram tape)))
  (implies (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 10384 pins prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))
       (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 656 pins prior))))
    (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
       (ts-matrix-aligned-p (+ (+ 4 pc) 4) 0 0 0 ell pos limit (ts-mp-env-at 10384 pins prior))
       (ts-ff-frame-aux-p after) (ts-dual-lut-ready-p after))))
 :hints (("Goal" :use (ts-midhist-root-on-the-original-history
     ts-midhist-the-contiguous-656-clock-prefix-delivers-the-original-trained-activation-vector-and-rms-divisor
     ts-midrms-the-scan-root-and-gain-sweep-reach-the-matrix-on-10384-consecutive-live-clocks
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 656) (j 9728))
     (:instance ts-midall-replaying-the-row-records-is-replaying-the-original-clock-history (n 64) (pins (nthcdr 656 pins)) (prior (ts-mp-state-at 656 pins prior)))
     (:instance ts-midkeep-the-complete-layer-normalization-generates-all-matrix-inputs-and-retains-the-original-residual
       (records (ts-midall-records 64 (nthcdr 656 pins))) (clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins))
       (read (nth 528 pins)) (hold (nth 529 pins)) (issue (nth 530 pins)) (digits (ts-fb-ticks 22 531 pins))
       (terminal (nth 553 pins)) (held (ts-fb-ticks 101 554 pins)) (store (nth 655 pins))))
   :in-theory (union-theories '(ts-midrms-domain natp unsigned-byte-p integer-range-p
      (:e expt) (:e integerp) (:e binary-+) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midhist-real-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 32 plan) (append (take 28 plan) (acl2::tp-rms :fn :x 64 ell pos)))))))
(local (defthmd ts-midhist-layer-cuts
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-midframe-program 63 ell pos (ts-fj-layer-state 28 ell pos ram tape) tape) (ts-fj-layer-state 32 ell pos ram tape)))
 :hints (("Goal" :in-theory (e/d (ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-midhist-real-plan-cuts
      acl2::s14-splitting-a-reference-plan-preserves-execution)
       (acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))
(defthmd ts-midhist-from-the-fifth-layer-square-sum-through-269072-consecutive-clocks-and-sampling-the-machine-commits-the-trained-token
 (let* ((prior (ts-mp-state-at 10384 all-pins entry)) (pins (nthcdr 10384 all-pins))
        (rom (acl2::stories260k-fixed-rom))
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
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p entry (ts-fj-layer-state 28 4 pos ram tape) tape)
     (ts-midrms-aligned-p 59 0 4 pos pos (nth 0 all-pins) entry) (ts-nc-live-window-p 269072 all-pins entry)
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 all-pins entry)))
     (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 656 all-pins entry)))
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual
       (pc 59) (ell 4) (limit pos) (ram (ts-fj-layer-state 28 4 pos ram tape)) (prior entry) (pins all-pins))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 10384) (pins all-pins) (prior entry))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 258688) (pins all-pins) (prior entry))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 10384) (j 0) (pins all-pins) (prior entry))
     (:instance ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token
       (prior (ts-mp-state-at 10384 all-pins entry)) (pins (nthcdr 10384 all-pins))))
    :in-theory (union-theories '(ts-midhist-layer-cuts ts-midrms-domain (:e member-equal) (:e unsigned-byte-p) (:e binary-+) (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
