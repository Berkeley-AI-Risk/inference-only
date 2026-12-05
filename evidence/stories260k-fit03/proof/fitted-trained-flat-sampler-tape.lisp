; Join the fitted score and sampler clocks before the final tape write.
(in-package "SV")
(include-book "fitted-trained-tape-stage-windows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defthmd ts-tape-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defun ts-range-tick-induct (n k i)
 (if (or (zp n) (zp i)) k (ts-range-tick-induct (1- n) (1+ k) (1- i)))))
(local (defthmd ts-range-tick-order
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n))))))
(local (defthmd ts-range-tick-at
 (implies (and (natp k) (natp n) (natp i) (< i n))
    (equal (nth i (ts-fb-ticks n k pins)) (nth (+ k i) pins)))
 :hints (("Goal" :induct (ts-range-tick-induct n k i)
       :expand ((ts-fb-ticks n k pins) (:free (v vs) (nth i (cons v vs))))
       :in-theory (e/d (ts-range-tick-induct ts-range-tick-order natp zp) (nth ts-fb-ticks))))))

(local (defun ts-tape-tick-count (n j) (if (zp n) j (ts-tape-tick-count (1- n) (1+ j)))))

(local (defthmd ts-tape-ticking-within-an-interval-selects-the-original-pins
 (implies (and (natp n) (natp j) (natp k) (natp span) (<= (+ j n) span))
   (equal (ts-fb-ticks n j (ts-fb-ticks span k pins)) (ts-fb-ticks n (+ k j) pins)))
 :hints (("Goal" :induct (ts-tape-tick-count n j)
   :in-theory (union-theories '((:induction ts-tape-tick-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-range-tick-at (i j) (n span)))
   :expand ((ts-fb-ticks n j (ts-fb-ticks span k pins)) (:free (idx) (ts-fb-ticks n idx pins)))
   :in-theory (union-theories '(natp zp posp acl2::commutativity-of-+ acl2::associativity-of-+
        acl2::commutativity-2-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-fb-ticks) (theory 'minimal-theory))))))

(local (defthmd ts-tape-the-two-draw-pins-are-the-next-two-ticks
 (equal (ts-fb-ticks 2 k pins) (list (nth k pins) (nth (1+ k) pins)))
 :hints (("Goal" :expand ((ts-fb-ticks 2 k pins) (ts-fb-ticks 1 (1+ k) pins))
   :in-theory (union-theories '(ts-fb-ticks (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-tape-the-two-pin-values-are-all-the-edge-uses
 (and (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
      (equal (ts-qn-env (list (car pin) (cadr pin)) prior) (ts-qn-env pin prior))
      (equal (ts-qn-bits-p (list (car pin) (cadr pin))) (ts-qn-bits-p pin)))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after ts-qn-env ts-qn-bits-p car-cons cdr-cons)
   (theory 'minimal-theory))))))


(local (defthmd ts-last-tick-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))

(local (defthmd ts-last-tick-normalized
 (equal (ts-row-state-after prior (list (car p) (cadr p))) (ts-row-state-after prior p))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(local (defthmd ts-last-one-pin
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior)) :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))
(local (defthmd ts-last-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-last-clock-span
 (implies (and (natp k) (natp n) (<= (+ k n) 269378) (<= n 262144) (ts-nc-live-window-p 269378 pins prior))
   (and (equal (len (ts-fb-ticks n k pins)) n)
      (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))
      (ts-head-clock-uncanceled-window-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior) 0)
      (equal (ts-row-replay (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))
      (equal (ts-head-arithmetic-slot-state n (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))))
 :hints (("Goal" :use (ts-last-live-interval (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269378) (i (+ k n)))
     (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks n k pins)) (pos 0) (prior (ts-mp-state-at k pins prior)))
     (:instance ts-range-tick-state (i n)) ts-fb-replaying-any-interval-reaches-the-same-physical-state)
   :in-theory (union-theories '(ts-last-indexed-slot-state-is-the-original-clock-state ts-range-length natp acl2::unicity-of-0 fix (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-last-draw-clocks
 (let ((draw (nth 268288 pins)) (rotate (nth 268289 pins)))
 (implies (ts-nc-live-window-p 269378 pins prior)
   (and (bitp (car draw)) (bitp (cadr draw)) (bitp (car rotate)) (bitp (cadr rotate))
      (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at 268288 pins prior)) 0)
      (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at 268289 pins prior)) 0)
      (equal (ts-row-state-after (ts-mp-state-at 268288 pins prior) (list (car draw) (cadr draw))) (ts-mp-state-at 268289 pins prior))
      (equal (ts-row-state-after (ts-mp-state-at 268289 pins prior) (list (car rotate) (cadr rotate))) (ts-mp-state-at 268290 pins prior)))))
 :hints (("Goal" :use ((:instance ts-last-one-pin (i 268288)) (:instance ts-last-one-pin (i 268289))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269378) (i 268289)) (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269378) (i 268290))
     (:instance ts-last-tick-next (k 268288)) (:instance ts-last-tick-next (k 268289)))
   :in-theory (union-theories '(ts-last-tick-normalized (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kfinal-the-first-ticked-pin-is-the-window-start
 (implies (posp n)
   (equal (nth 0 (ts-fb-ticks n k pins)) (nth k pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n k pins))
    :in-theory (union-theories '(posp nth zp car-cons cdr-cons (:e zp) (:e equal) (:e consp))
       (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd ts-kfinal-a-fitted-vocabulary-frame-and-pin-window-establish-the-scoring-scan
 (let ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)))
 (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p
         prior (ts-head-logit-reference-normalization pos ram tape) tape))
  (ts-head-maximum-qualified-scan-p clears head prior)))
 :hints (("Goal" :use (
     ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
     (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 4096 0 pins)) (pos 0))
     (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 262144 4096 pins))
         (prior (ts-row-replay (ts-fb-ticks 4096 0 pins) prior)) (pos 0))
     (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined (frame prior)
         (normalized (ts-head-logit-reference-normalization pos ram tape)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269378) (i 4097))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 4096) (k 0))
     (:instance ts-range-tick-env (k 4096) (n 262144) (i 0)))
  :expand ((ts-nc-live-window-p 4097 pins prior) (ts-fb-ticks 4096 0 pins)
           (ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-kfinal-the-first-ticked-pin-is-the-window-start ts-cdf-clock-initial-slot ts-mp-env-at ts-join-score-clocks-p ts-head-maximum-qualified-scan-p
      ts-qn-env (:e posp) (:e natp) (:e zp) (:e binary-+) (:e <) (:e equal) car-cons cdr-cons (:e car) (:e cdr))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-the-checked-mass-scan-enters-a-live-draw-with-a-defined-total
 (let ((start (ts-cdf-draw-entry clears head-pins frame mass-pins)))
  (implies (and (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                                        product-pins cdf-pins pos ram tape))
   (and (ts-control-live-phase-p 5 t (ts-row-edge-env rst rx start))
        (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx start))))))
 :hints (("Goal" :use (
     (:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample (next-rst rst) (next-rx rx))
     (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample (next-rst rst) (next-rx rx)))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-control-live-phase-p ts-cdf-draw-entry
       (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-the-checked-draw-enters-a-ready-product
 (let* ((draw (ts-cdf-draw-entry clears head-pins frame mass-pins))
        (env (ts-row-edge-env rst rx draw))
        (total (svex-eval (ts-mass-scan-total-form) env))
        (word (acl2::ts-draw (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
        (product (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx)))
  (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                                    product-pins cdf-pins pos ram tape)
    (ts-product-clock-ready-p 0 total word 0 (ts-row-edge-env (caar product-pins) (cadar product-pins) product))))
 :hints (("Goal" :use (
    ts-kfinal-the-checked-mass-scan-enters-a-live-draw-with-a-defined-total
    (:instance ts-cdf-draw-initializes-a-ready-product (prior (ts-cdf-draw-entry clears head-pins frame mass-pins))))
  :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-generator-words ts-cdf-draw-history-reaches-the-product
     ts-cdf-product-entry (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-the-checked-product-enters-the-first-cdf-row
 (let* ((draw (ts-cdf-draw-entry clears head-pins frame mass-pins))
        (total (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx draw)))
        (word (acl2::ts-draw (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
        (select (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))
        (start (ts-head-arithmetic-slot-env 0 cdf-pins select)))
 (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                                    product-pins cdf-pins pos ram tape)
    (ts-cdf-clock-contacts-at 0 (acl2::ts-target word total) start)))
 :hints (("Goal" :use (
    ts-kfinal-the-checked-draw-enters-a-ready-product
    (:instance ts-product-clock-initialized-window-reaches-reference-target
        (history product-pins) (next-rst (car (nth 0 cdf-pins))) (next-rx (cadr (nth 0 cdf-pins)))
        (prior (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx))
        (total (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins))))
        (word (acl2::ts-draw (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))))
  :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-clock-initial-slot ts-cdf-selection-entry
      ts-cdf-clock-contacts-at (:e ts-cdf-clock-phase-at) (:e ts-cdf-clock-row-at) (:e equal))
     (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-tape-flat-sampler-cuts-are-the-actual-fitted-states
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)))
  (implies (ts-nc-live-window-p 269378 pins prior)
    (and (equal (ts-row-replay clears prior) (ts-mp-state-at 4096 pins prior))
         (equal (ts-head-arithmetic-slot-state 262144 head (ts-row-replay clears prior)) (ts-mp-state-at 266240 pins prior))
         (equal (ts-cdf-draw-entry clears head prior mass) (ts-mp-state-at 268288 pins prior))
         (equal (ts-cdf-product-entry clears head prior mass (car p) (cadr p) (car q) (cadr q))
                (ts-mp-state-at 268290 pins prior))
         (equal (ts-cdf-selection-entry clears head prior mass (car p) (cadr p) (car q) (cadr q) product)
                (ts-mp-state-at 268354 pins prior)))))
 :hints (("Goal" :use (ts-last-draw-clocks
    (:instance ts-last-clock-span (k 0) (n 4096)) (:instance ts-last-clock-span (k 4096) (n 262144))
    (:instance ts-last-clock-span (k 266240) (n 2048)) (:instance ts-last-clock-span (k 268290) (n 64)))
   :in-theory (union-theories '(ts-last-zero ts-cdf-draw-entry ts-cdf-product-entry ts-cdf-selection-entry
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-flat-run-qualifies-the-entire-sampler
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior
         (ts-head-logit-reference-normalization pos ram tape) tape))
    (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape)))
 :hints (("Goal" :use (ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
     ts-kfinal-a-fitted-vocabulary-frame-and-pin-window-establish-the-scoring-scan)
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-join-sampling-clocks-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-tape-the-two-draw-pin-pairs-can-be-used-directly
 (equal (ts-tape-active-history-p (list (list (car p) (cadr p)) (list (car q) (cadr q))) prior)
        (ts-tape-active-history-p (list p q) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-tape-active-history-p ts-tape-the-two-pin-values-are-all-the-edge-uses
    car-cons cdr-cons endp (:e car) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-tape-the-flat-head-and-mass-are-active-histories
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins))
        (score (ts-mp-state-at 4096 pins prior)) (mass-start (ts-mp-state-at 266240 pins prior)))
  (implies (and (ts-nc-live-window-p 269378 pins prior)
       (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape))
    (and (ts-tape-active-history-p head score) (ts-tape-active-history-p mass mass-start))))
 :hints (("Goal" :use (ts-tape-flat-sampler-cuts-are-the-actual-fitted-states
     (:instance ts-last-clock-span (k 4096) (n 262144)) (:instance ts-last-clock-span (k 266240) (n 2048))
     (:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac
        (clears (ts-fb-ticks 4096 0 pins)) (pins (ts-fb-ticks 262144 4096 pins)) (frame prior))
     (:instance ts-tape-all-vocabulary-mac-edges-keep-the-tape (n 262144) (pins (ts-fb-ticks 262144 4096 pins))
        (prior (ts-mp-state-at 4096 pins prior)))
     (:instance ts-tape-all-mass-scan-edges-keep-the-tape (n 2048) (pins (ts-fb-ticks 2048 266240 pins))
        (prior (ts-mp-state-at 266240 pins prior)) (best (ts-head-maximum-model-rows 512 prior 0)))
     (:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n 0) (frame prior)
        (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (mass-pins (ts-fb-ticks 2048 266240 pins)))
     (:instance ts-tape-indexed-and-list-active-histories-agree (n 262144) (pins (ts-fb-ticks 262144 4096 pins))
        (prior (ts-mp-state-at 4096 pins prior)))
     (:instance ts-tape-indexed-and-list-active-histories-agree (n 2048) (pins (ts-fb-ticks 2048 266240 pins))
        (prior (ts-mp-state-at 266240 pins prior))))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-tape-ticking-within-an-interval-selects-the-original-pins
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:e natp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-flat-draw-and-product-are-active-histories
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins))
        (draw (ts-mp-state-at 268288 pins prior)) (product-start (ts-mp-state-at 268290 pins prior)))
  (implies (and (ts-nc-live-window-p 269378 pins prior)
       (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape))
    (and (ts-tape-active-history-p (ts-fb-ticks 2 268288 pins) draw)
         (ts-tape-active-history-p product product-start))))
 :hints (("Goal" :use (ts-tape-flat-sampler-cuts-are-the-actual-fitted-states
     (:instance ts-kfinal-the-checked-mass-scan-enters-a-live-draw-with-a-defined-total
       (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
       (mass-pins (ts-fb-ticks 2048 266240 pins)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
       (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
       (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins)))
     (:instance ts-kfinal-the-checked-draw-enters-a-ready-product
       (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
       (mass-pins (ts-fb-ticks 2048 266240 pins)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
       (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
       (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins)))
     (:instance ts-tape-each-of-the-two-draw-edges-keeps-the-tape
       (prior (ts-mp-state-at 268288 pins prior)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
       (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins))))
     (:instance ts-tape-the-scaled-draw-product-clocks-keep-the-tape
       (history (ts-fb-ticks 64 268290 pins)) (prior (ts-mp-state-at 268290 pins prior)) (k 0) (work 0) (pos 0)
       (total (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)))
       (word (acl2::ts-draw (ts-cdf-generator-words (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins)
                 prior (ts-fb-ticks 2048 266240 pins) (car (nth 268288 pins)) (cadr (nth 268288 pins)))))))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-tape-the-two-draw-pins-are-the-next-two-ticks
      ts-tape-the-two-draw-pin-pairs-can-be-used-directly ts-mp-env-at ts-qn-env
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-tape-the-flat-cdf-prefix-is-an-active-history
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins))
        (start (ts-mp-state-at 268354 pins prior)))
  (implies (and (ts-nc-live-window-p 269378 pins prior)
       (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape))
    (ts-tape-active-history-p (ts-fb-ticks 1023 268354 pins) start)))
 :hints (("Goal" :use (ts-tape-flat-sampler-cuts-are-the-actual-fitted-states
     (:instance ts-last-clock-span (k 268354) (n 1024))
     (:instance ts-kfinal-the-checked-product-enters-the-first-cdf-row
       (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
       (mass-pins (ts-fb-ticks 2048 266240 pins)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
       (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
       (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins)))
     (:instance ts-tape-the-cdf-keeps-the-tape-until-the-final-crossing
       (n 1023) (pins (ts-fb-ticks 1024 268354 pins)) (prior (ts-mp-state-at 268354 pins prior))
       (target (acl2::ts-target
         (acl2::ts-draw (ts-cdf-generator-words (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins)
                      prior (ts-fb-ticks 2048 266240 pins) (car (nth 268288 pins)) (cadr (nth 268288 pins))))
         (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)))))
     (:instance ts-tape-indexed-and-list-active-histories-agree (n 1023) (pins (ts-fb-ticks 1024 268354 pins))
       (prior (ts-mp-state-at 268354 pins prior))))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-tape-ticking-within-an-interval-selects-the-original-pins
       ts-mp-env-at ts-qn-env (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-active-ticked-intervals-join-on-the-original-trace
 (implies (and (natp k) (natp a) (natp b)
     (ts-tape-active-history-p (ts-fb-ticks a k pins) (ts-mp-state-at k pins prior))
     (ts-tape-active-history-p (ts-fb-ticks b (+ k a) pins) (ts-mp-state-at (+ k a) pins prior)))
   (ts-tape-active-history-p (ts-fb-ticks (+ a b) k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :use (ts-tape-join-ticks
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n a))
    (:instance ts-tape-active-history-composes-over-adjacent-clocks
       (a (ts-fb-ticks a k pins)) (b (ts-fb-ticks b (+ k a) pins)) (prior (ts-mp-state-at k pins prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-the-flat-sampler-prefix-keeps-the-tape-until-commit
 (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior
         (ts-head-logit-reference-normalization pos ram tape) tape))
   (ts-tape-active-history-p (ts-fb-ticks 265281 4096 pins) (ts-mp-state-at 4096 pins prior)))
 :hints (("Goal" :use (ts-tape-the-flat-run-qualifies-the-entire-sampler
     ts-tape-the-flat-head-and-mass-are-active-histories ts-tape-the-flat-draw-and-product-are-active-histories
     ts-tape-the-flat-cdf-prefix-is-an-active-history
     (:instance ts-tape-active-ticked-intervals-join-on-the-original-trace (k 4096) (a 262144) (b 2048))
     (:instance ts-tape-active-ticked-intervals-join-on-the-original-trace (k 4096) (a 264192) (b 2))
     (:instance ts-tape-active-ticked-intervals-join-on-the-original-trace (k 4096) (a 264194) (b 64))
     (:instance ts-tape-active-ticked-intervals-join-on-the-original-trace (k 4096) (a 264258) (b 1023)))
   :in-theory (union-theories '((:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
