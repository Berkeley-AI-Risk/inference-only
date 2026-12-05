; Derive the serial protocol inputs on every clock from an accepted STEP through its sampled commit.
(in-package "SV")
(include-book "fitted-trained-accepted-commit-next-request" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))


(local (defthmd ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
 (implies (natp clear)
   (equal (append (append serial-prefix (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
                     (ts-fb-ticks 268288 0 (nthcdr clear pins)))
          (append serial-prefix (cons (list rst rx) (ts-fb-ticks (+ clear 268288) 0 pins)))))
 :hints (("Goal" :use (
    (:instance ts-tailframe-shift-ticks (n 268288) (j 0) (k clear))
    (:instance ts-tailframe-join (a clear) (b 268288) (k 0))
    (:instance ts-tailframe-append-associative
       (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
       (c (ts-fb-ticks 268288 0 (nthcdr clear pins)))))
  :in-theory (union-theories '(binary-append acl2::unicity-of-0 fix-of-number
    car-cons cdr-cons (:e endp) (:e consp) (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw
 (equal (+ 268288 (ts-kfinal-request-clearing-clock cached limit))
        (ts-lpos-request-draw-clock cached limit))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
     ts-lpos-request-draw-clock ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock
     ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-the-qualified-request-supplies-the-ready-sampler-frame
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (clear (ts-kfinal-request-clearing-clock cached limit)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-last-ready-p (nthcdr clear pins) (ts-mp-state-at clear pins start))))
 :hints (("Goal" :use (
    (:instance ts-kfinal-request-clearing-clock-cuts (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-the-accepted-step-keeps-the-sampler-idle-up-through-scoring-entry
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-the-live-accepted-request-supplies-uart-controls-until-the-draw
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
       (clear (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
      (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 0 pins)))
      (prior (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
       (prefix (append serial-prefix (cons (list rst rx) (ts-fb-ticks (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) 0 pins))))
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (k 0)
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :in-theory (union-theories '(ts-last-ready-p ts-rng-words-p ts-lpos-launched-state
       ts-head-logit-replay-of-appended-history ts-ft-shifting-the-input-to-any-clock-preserves-its-observations ts-tailframe-zero
       ts-row-replay car-cons cdr-cons endp (:e endp) (:e consp) (:e car) (:e cdr)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0
       fix-of-number natp (:compound-recognizer acl2::natp-compound-recognizer)
       (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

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




(local (defthmd ts-wire-eval-bit-mux
 (implies (bitp (svex-eval test env))
    (equal (svex-eval (svex-call '?* (list test yes no)) env)
           (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?* bitp) ((tau-system)))))))

(local (defthmd ts-wire-the-commit-mux-uses-the-payload-only-on-commit
 (let ((commit (svex-eval (ts-cdf-commit-form) env)))
  (implies (bitp commit)
   (equal (svex-eval (ts-link-commit-payload) env) (if (equal commit 1) (svex-eval (ts-cdf-tape-payload) env) 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-link-commit-payload ts-cdf-commit-form ts-wire-eval-bit-mux
        ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not-induct t))))

(defthmd ts-wire-a-typed-live-crossing-with-a-defined-selected-token-supplies-serial-controls
 (let* ((row (svex-eval (ts-sampler-current-row-form) env))
        (commit (svex-eval (ts-cdf-commit-form) env)))
  (implies (and (ts-control-live-phase-p 9 t env) (unsigned-byte-p 9 row)
       (implies (equal commit 1) (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
    (ts-link-core-inputs-p env)))
 :hints (("Goal" :use (ts-cdf-commit-is-one-exactly-on-row-511
      ts-wire-the-commit-mux-uses-the-payload-only-on-commit)
   :cases ((equal (svex-eval (ts-sampler-current-row-form) env) 511))
   :in-theory (union-theories '(ts-control-live-phase-p ts-link-core-inputs-p
       ts-settings-commit-row-field ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
       ts-row-eval-of-integer ts-product-clock-defined-operands-p car-cons cdr-cons endp
       (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e member-equal) (:e unsigned-byte-p) (:e bitp) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-wire-all-cdf-scan-indices-supply-typed-control-if-the-final-payload-fits
 (let ((env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (< n 1024) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
        (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior))
        (implies (equal n 1023) (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
   (and (ts-qn-bits-p (nth n pins)) (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
    ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target ts-mass-scan-indexed-edge-has-live-pins
    ts-tape-cdf-address-is-the-last-crossing-only-at-1023
    (:instance ts-cdf-commit-is-one-exactly-on-row-511 (env (ts-head-arithmetic-slot-env n pins prior)))
    (:instance ts-wire-a-typed-live-crossing-with-a-defined-selected-token-supplies-serial-controls
        (env (ts-head-arithmetic-slot-env n pins prior)))
    (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
        (env (ts-head-arithmetic-slot-env n pins prior))))
   :cases ((equal (ts-cdf-clock-phase-at n) 9))
   :in-theory (union-theories '(ts-control-live-phase-p ts-cdf-clock-contacts-at ts-qn-bits-p
      acl2::loghead-identity unsigned-byte-p integer-range-p natp (:e expt) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-wire-each-of-the-two-draw-edges-supplies-the-serial-controls
 (let* ((env (ts-row-edge-env rst rx prior))
        (second (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx)))))
 (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
      (ts-control-live-phase-p 5 t env) (equal (svex-eval (ts-control-cancel-form) second) 0)
      (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) env))
      (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) env)))
   (ts-link-core-history-p (list (list rst rx) (list rotate-rst rotate-rx)) prior)))
 :hints (("Goal" :use (
   (:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
      (next-rst rotate-rst) (next-rx rotate-rx))
   (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase (env (ts-row-edge-env rst rx prior)))
   (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
      (env (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))))
  :in-theory (union-theories '(ts-link-core-history-p ts-control-live-phase-p ts-qn-env ts-qn-bits-p (:e unsigned-byte-p)
       endp car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e <) (:e unsigned-byte-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-wire-an-empty-history-is-qualified
 (implies (not (consp history)) (ts-link-core-history-p history prior))
 :hints (("Goal" :in-theory (union-theories '(ts-link-core-history-p endp) (theory 'minimal-theory))))))

(local (defthmd ts-wire-a-nonempty-product-tail-precedes-digit-63
 (implies (and (consp (cdr history)) (unsigned-byte-p 6 k) (equal (+ k (len history)) 64))
   (< k 63))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p len)))))

(defthmd ts-wire-the-scaled-draw-product-clocks-supply-the-serial-controls
 (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
 (implies (and (equal (+ k (len history)) 64) (ts-product-clock-ready-p k total word work first)
               (ts-head-clock-uncanceled-window-p history prior pos))
    (ts-link-core-history-p history prior)))
 :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
     :in-theory (union-theories '((:induction ts-product-clock-run-induction)
           endp len car-cons cdr-cons (:e consp) (:e equal) (:e binary-+)) (theory 'minimal-theory))
     :do-not '(preprocess generalize eliminate-destructors))
   ("Subgoal *1/2" :cases ((consp (cdr history)))
    :use (ts-wire-a-nonempty-product-tail-precedes-digit-63
         (:instance ts-wire-an-empty-history-is-qualified
            (history (cdr history)) (prior (ts-row-state-after prior (car history))))
         ts-product-clock-live-window-supplies-pins-and-next-cancellation
         ts-product-clock-next-index-and-shift-remain-in-range
         (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
         (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                     (rst (caar history)) (rx (cadar history)) (next-rst (caadr history)) (next-rx (cadadr history)))
         (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
                     (env (ts-row-edge-env (caar history) (cadar history) prior))))
    :expand ((ts-link-core-history-p history prior))
    :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p ts-qn-env ts-qn-bits-p
        ts-product-clock-logtail-one-is-floor-half unsigned-byte-p integer-range-p posp natp zp endp len
        acl2::nfix-when-natp (:type-prescription len) acl2::fold-consts-in-+ commutativity-of-+
        associativity-of-+ fix-of-number unicity-of-0 car-cons cdr-cons
        (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal) (:e <) (:e binary-+) (:e expt))
        (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors))
  ("Subgoal *1/1" :expand ((ts-link-core-history-p history prior))
     :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory)))))


(local (defthmd ts-tailbus-extend-prefix
 (let ((p (nth n pins)))
 (implies (and (natp n) (< n (len pins)) (ts-link-core-history-p (take n pins) prior)
      (bitp (car p)) (bitp (cadr p)) (ts-link-core-inputs-p (ts-head-arithmetic-slot-env n pins prior)))
   (ts-link-core-history-p (take (1+ n) pins) prior)))
 :hints (("Goal" :use (ts-head-logit-take-successor-splits-off-one-sample ts-head-logit-slot-state-replays-the-taken-prefix
      (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories (a (take n pins)) (b (list (nth n pins)))))
   :expand ((:free (st) (ts-link-core-history-p (list (nth n pins)) st)) (:free (st) (ts-link-core-history-p nil st)))
   :in-theory (union-theories '(ts-head-arithmetic-slot-env car-cons cdr-cons endp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-tailbus-count (n) (if (zp n) 0 (1+ (ts-tailbus-count (1- n))))))
(local (defthmd ts-tailbus-previous
 (implies (and (posp n) (<= n (len pins)) (<= n limit))
    (and (natp (1- n)) (< (1- n) (len pins)) (<= (1- n) (len pins)) (< (1- n) limit) (<= (1- n) limit) (equal (1+ (1- n)) n)))))

(local (defthmd ts-tailbus-take-ticks
 (implies (natp n) (equal (take n (ts-fb-ticks n k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))


(defthmd ts-wire-the-cdf-history-supplies-serial-controls-through-its-last-clock
 (implies (and (natp n) (<= n 1024) (<= n (len pins))
       (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior))
       (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) (ts-head-arithmetic-slot-env 1023 pins prior))))
   (ts-link-core-history-p (take n pins) prior))
 :hints (("Goal" :induct (ts-tailbus-count n)
   :in-theory (union-theories '((:induction ts-tailbus-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-tailbus-previous (limit 1024))
     (:instance ts-wire-all-cdf-scan-indices-supply-typed-control-if-the-final-payload-fits (n (1- n)))
     (:instance ts-tailbus-extend-prefix (n (1- n))))
   :in-theory (union-theories '(natp zp posp ts-qn-bits-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(acl2::take-of-zero ts-link-core-history-p natp zp endp
       (:e zp) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory)))))


(local (defthmd ts-wire-the-two-draw-pin-pairs-can-be-used-directly
 (equal (ts-link-core-history-p (list (list (car p) (cadr p)) (list (car q) (cadr q))) prior)
        (ts-link-core-history-p (list p q) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-link-core-history-p ts-tape-the-two-pin-values-are-all-the-edge-uses
    car-cons cdr-cons endp (:e car) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-wire-the-flat-draw-and-product-supply-serial-histories
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins))
        (draw (ts-mp-state-at 268288 pins prior)) (product-start (ts-mp-state-at 268290 pins prior)))
  (implies (and (ts-nc-live-window-p 269378 pins prior)
       (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape))
    (and (ts-link-core-history-p (ts-fb-ticks 2 268288 pins) draw)
         (ts-link-core-history-p product product-start))))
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
     (:instance ts-wire-each-of-the-two-draw-edges-supplies-the-serial-controls
       (prior (ts-mp-state-at 268288 pins prior)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
       (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins))))
     (:instance ts-wire-the-scaled-draw-product-clocks-supply-the-serial-controls
       (history (ts-fb-ticks 64 268290 pins)) (prior (ts-mp-state-at 268290 pins prior)) (k 0) (work 0) (pos 0)
       (total (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior)))
       (word (acl2::ts-draw (ts-cdf-generator-words (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins)
                 prior (ts-fb-ticks 2048 266240 pins) (car (nth 268288 pins)) (cadr (nth 268288 pins)))))))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-tape-the-two-draw-pins-are-the-next-two-ticks
      ts-wire-the-two-draw-pin-pairs-can-be-used-directly ts-mp-env-at ts-qn-env
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-wire-the-executable-vocabulary-choice-fits-the-wire-token
 (unsigned-byte-p 9 (car (acl2::ts-sample (ts-head-maximum-reference-score-vector pos ram tape)
             (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))) words)))
 :hints (("Goal" :use (ts-cdf-full-prefix-choice-is-the-reference-sampled-token
       (:instance ts-cdf-prefix-choice-fits-the-register (rows 512) (scores (ts-head-maximum-reference-score-vector pos ram tape))
          (target (ts-cdf-model-target (ts-head-maximum-reference-score-vector pos ram tape) words))))
   :in-theory (union-theories '(ts-mass-scan-table-is-the-fixed-reference-exponential
      (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-wire-the-flat-final-crossing-payload-is-a-wire-token
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior)
       (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape))
    (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload)
          (ts-head-arithmetic-slot-env 1023 cdf (ts-mp-state-at 268354 pins prior))))))
 :hints (("Goal" :use (ts-tape-flat-sampler-cuts-are-the-actual-fitted-states
    (:instance ts-cdf-last-cross-commits-the-executable-sampled-token-to-tape
      (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
      (mass-pins (ts-fb-ticks 2048 266240 pins)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
      (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
      (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins)))
    (:instance ts-wire-the-executable-vocabulary-choice-fits-the-wire-token
      (words (ts-cdf-generator-words (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins)
         prior (ts-fb-ticks 2048 266240 pins) (car (nth 268288 pins)) (cadr (nth 268288 pins))))))
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-wire-the-flat-cdf-supplies-serial-controls-through-commit
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
        (mass (ts-fb-ticks 2048 266240 pins)) (p (nth 268288 pins)) (q (nth 268289 pins))
        (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins))
        (start (ts-mp-state-at 268354 pins prior)))
  (implies (and (ts-nc-live-window-p 269378 pins prior)
       (ts-cdf-complete-scan-p clears head prior mass (car p) (cadr p) (car q) (cadr q) product cdf pos ram tape))
    (ts-link-core-history-p cdf start)))
 :hints (("Goal" :use (ts-tape-flat-sampler-cuts-are-the-actual-fitted-states
     ts-wire-the-flat-final-crossing-payload-is-a-wire-token
     (:instance ts-last-clock-span (k 268354) (n 1024))
     (:instance ts-kfinal-the-checked-product-enters-the-first-cdf-row
       (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior)
       (mass-pins (ts-fb-ticks 2048 266240 pins)) (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
       (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
       (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins)))
     (:instance ts-wire-the-cdf-history-supplies-serial-controls-through-its-last-clock
       (n 1024) (pins (ts-fb-ticks 1024 268354 pins)) (prior (ts-mp-state-at 268354 pins prior))
       (target (acl2::ts-target
         (acl2::ts-draw (ts-cdf-generator-words (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins)
                      prior (ts-fb-ticks 2048 266240 pins) (car (nth 268288 pins)) (cadr (nth 268288 pins))))
         (svex-eval (ts-mass-scan-total-form) (ts-mp-env-at 268288 pins prior))))))
   :in-theory (union-theories '(ts-cdf-complete-scan-p ts-tailbus-take-ticks
       ts-mp-env-at ts-qn-env (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-wire-adjacent-ticked-intervals-are-one-serial-history
 (implies (and (natp k) (natp a) (natp b)
     (ts-link-core-history-p (ts-fb-ticks a k pins) (ts-mp-state-at k pins prior))
     (ts-link-core-history-p (ts-fb-ticks b (+ k a) pins) (ts-mp-state-at (+ k a) pins prior)))
   (ts-link-core-history-p (ts-fb-ticks (+ a b) k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :use (ts-tape-join-ticks
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n a))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
       (a (ts-fb-ticks a k pins)) (b (ts-fb-ticks b (+ k a) pins)) (prior (ts-mp-state-at k pins prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-wire-the-flat-sampler-from-draw-through-commit-supplies-the-serial-controls
 (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-head-logit-reference-normalization pos ram tape) tape))
   (ts-link-core-history-p (ts-fb-ticks 1090 268288 pins) (ts-mp-state-at 268288 pins prior)))
 :hints (("Goal" :use (ts-tape-the-flat-run-qualifies-the-entire-sampler
     ts-wire-the-flat-draw-and-product-supply-serial-histories ts-wire-the-flat-cdf-supplies-serial-controls-through-commit
     (:instance ts-wire-adjacent-ticked-intervals-are-one-serial-history (k 268288) (a 2) (b 64))
     (:instance ts-wire-adjacent-ticked-intervals-are-one-serial-history (k 268288) (a 66) (b 1024)))
   :in-theory (union-theories '((:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-wire-the-cdf-completion-is-1090-clocks-after-the-draw
 (equal (+ 1090 (ts-lpos-request-draw-clock cached limit)) (ts-lpos-request-commit-clock cached limit))
 :hints (("Goal" :in-theory (enable ts-lpos-request-draw-clock ts-lpos-request-commit-clock
     ts-lpos-draw-clock ts-lpos-commit-clock ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock
     ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-wire-an-accepted-request-supplies-serial-controls-from-draw-through-commit
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (draw (ts-lpos-request-draw-clock cached limit))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start))
    (ts-link-core-history-p (ts-fb-ticks 1090 draw pins) (ts-mp-state-at draw pins start))))
 :hints (("Goal" :use (
     ts-kfinal-the-qualified-request-supplies-the-ready-sampler-frame
     (:instance ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw (limit (ts-lpos-request-limit regs)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (j 0)
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     (:instance ts-kfinal-request-clearing-clock-cuts
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-kfinal-an-accepted-step-attaches-the-final-normalizer-to-the-scoring-frame
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-wire-the-flat-sampler-from-draw-through-commit-supplies-the-serial-controls
        (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
        (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
        (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins
                 (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))))
  :in-theory (union-theories '(ts-tailframe-shift-ticks ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number acl2::unicity-of-0 natp
      (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-wire-the-whole-live-accepted-request-supplies-the-serial-controls-through-commit
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
        (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins) (ts-nc-live-window-p end pins start))
    (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks end 0 pins)) prior)))
 :hints (("Goal" :use (
     ts-wire-an-accepted-request-supplies-serial-controls-from-draw-through-commit
     (:instance ts-kfinal-the-live-accepted-request-supplies-uart-controls-until-the-draw
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-kfinal-request-clearing-clock-cuts
        (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw (limit (ts-lpos-request-limit regs)))
     (:instance ts-wire-the-cdf-completion-is-1090-clocks-after-the-draw (limit (ts-lpos-request-limit regs)))
     (:instance ts-tailframe-join (a (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs))) (k 0) (b 1090))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
        (n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs))) (k 0)
        (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
     (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
       (a (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 0 pins)))
       (b (ts-fb-ticks 1090 (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
  :expand ((append (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 0 pins))
                  (ts-fb-ticks 1090 (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) pins)))
  :in-theory (union-theories '(ts-tailframe-zero ts-lpos-launched-state ts-row-replay binary-append
      acl2::commutativity-of-+ acl2::fold-consts-in-+ acl2::associativity-of-+ fix-of-number acl2::unicity-of-0 natp
      (:compound-recognizer acl2::natp-compound-recognizer) car-cons cdr-cons endp
      (:e car) (:e cdr) (:e endp) (:e consp) (:e natp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
