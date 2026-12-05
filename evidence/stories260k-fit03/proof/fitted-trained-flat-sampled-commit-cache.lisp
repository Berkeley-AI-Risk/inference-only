; Keep the earlier-position cache from the first vocabulary score through sampled commit.
(in-package "SV")
(include-book "fitted-trained-terminal-and-sampler-cache-retention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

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

(local (defthmd ts-kfinal-a-complete-scan-has-qualified-vocabulary-clocks
 (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins pos ram tape)
   (ts-head-maximum-qualified-scan-p clears head-pins frame))
 :hints (("Goal" :in-theory (union-theories '(ts-cdf-complete-scan-p) (theory 'minimal-theory))))))
(local (defthmd ts-kfinal-computing-all-head-rows-keeps-the-cache
 (let* ((scoring (ts-row-replay clears frame)) (mass (ts-head-arithmetic-slot-state 262144 head-pins scoring)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                              product-pins cdf-pins pos ram tape))
  (equal (ts-kbus-original v head col inner ell mass) (ts-kbus-original v head col inner ell scoring))))
 :hints (("Goal" :use (ts-kfinal-a-complete-scan-has-qualified-vocabulary-clocks
    (:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head-pins))
    (:instance ts-kfinal-all-vocabulary-scoring-clocks-retain-every-cache-word
       (n 262144) (pins head-pins) (prior (ts-row-replay clears frame))))
  :in-theory (union-theories '(ts-head-maximum-qualified-scan-p (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kfinal-computing-all-masses-keeps-the-cache
 (let* ((mass (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
        (draw (ts-cdf-draw-entry clears head-pins frame mass-pins)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                              product-pins cdf-pins pos ram tape))
  (equal (ts-kbus-original v head col inner ell draw) (ts-kbus-original v head col inner ell mass))))
 :hints (("Goal" :use (
    (:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n 0))
    (:instance ts-kfinal-all-mass-scan-clocks-retain-every-cache-word (n 2048) (pins mass-pins)
       (best (ts-head-maximum-model-rows 512 frame 0))
       (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
  :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-draw-entry (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kfinal-the-initial-draw-keeps-the-cache
 (let* ((draw (ts-cdf-draw-entry clears head-pins frame mass-pins))
        (product (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                              product-pins cdf-pins pos ram tape))
  (equal (ts-kbus-original v head col inner ell product) (ts-kbus-original v head col inner ell draw))))
 :hints (("Goal" :use (ts-kfinal-the-checked-mass-scan-enters-a-live-draw-with-a-defined-total
    (:instance ts-kfinal-the-two-draw-clocks-retain-every-cache-word
       (prior (ts-cdf-draw-entry clears head-pins frame mass-pins))))
  :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-product-entry (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kfinal-computing-the-target-keeps-the-cache
 (let* ((product (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx))
        (select (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                              product-pins cdf-pins pos ram tape))
  (equal (ts-kbus-original v head col inner ell select) (ts-kbus-original v head col inner ell product))))
 :hints (("Goal" :use (ts-kfinal-the-checked-draw-enters-a-ready-product
    (:instance ts-kfinal-all-scaled-draw-product-clocks-retain-every-cache-word
         (history product-pins) (k 0) (pos 0) (work 0)
         (prior (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx))
         (total (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins))))
         (word (acl2::ts-draw (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))))
  :in-theory (union-theories '(ts-cdf-complete-scan-p ts-cdf-selection-entry (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kfinal-scanning-the-cdf-keeps-the-cache-on-commit
 (let* ((select (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))
        (out (ts-head-arithmetic-slot-state 1024 cdf-pins select)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                              product-pins cdf-pins pos ram tape))
  (equal (ts-kbus-original v head col inner ell out) (ts-kbus-original v head col inner ell select))))
 :hints (("Goal" :use (ts-kfinal-the-checked-product-enters-the-first-cdf-row
    (:instance ts-kfinal-all-cdf-read-and-crossing-clocks-retain-every-cache-word
         (n 1024) (pins cdf-pins) (prior (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))
         (target (acl2::ts-target (acl2::ts-draw (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
                (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins)))))))
   :in-theory (union-theories '(ts-cdf-complete-scan-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kfinal-from-vocabulary-start-through-sampled-commit-the-cache-is-unchanged
 (let ((select (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
 (implies (and (booleanp v) (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx
                                     product-pins cdf-pins pos ram tape))
   (equal (ts-kbus-original v head col inner ell (ts-head-arithmetic-slot-state 1024 cdf-pins select))
          (ts-kbus-original v head col inner ell (ts-row-replay clears frame)))))
 :hints (("Goal" :use (
     ts-kfinal-computing-all-head-rows-keeps-the-cache ts-kfinal-computing-all-masses-keeps-the-cache
     ts-kfinal-the-initial-draw-keeps-the-cache ts-kfinal-computing-the-target-keeps-the-cache
     ts-kfinal-scanning-the-cdf-keeps-the-cache-on-commit)
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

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

(defthmd ts-kfinal-the-flat-post-clear-trace-retains-the-cache-at-the-commit
 (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p
         prior (ts-head-logit-reference-normalization pos ram tape) tape)
      (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 269378 pins prior))
          (ts-kbus-original v head col inner ell (ts-mp-state-at 4096 pins prior))))
 :hints (("Goal" :use (
     ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
     ts-kfinal-a-fitted-vocabulary-frame-and-pin-window-establish-the-scoring-scan
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 4096) (k 0))
     (:instance ts-kfinal-from-vocabulary-start-through-sampled-commit-the-cache-is-unchanged
        (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
        (mass-pins (ts-fb-ticks 2048 266240 pins))
        (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
        (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
        (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-join-sampling-clocks-p (:e natp) (:e zp) (:e binary-+) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
