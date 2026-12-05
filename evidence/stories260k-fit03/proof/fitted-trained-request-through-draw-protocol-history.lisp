; Derive the serial protocol inputs during all vocabulary-scoring and mass-scan clocks before the draw.
(in-package "SV")
(include-book "fitted-trained-request-to-sampler-protocol-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(defun ts-tailbus-scoring-busy-form ()
 (svex-call '?* (list (svex-call '=== (list (ts-head-clock-control-word) 355)) (ts-control-core-busy-form) 0)))
(defun ts-tailbus-scoring-busy-reference ()
 (svex-call '?* (list (svex-call '=== (list (ts-head-clock-control-word) 355)) 1 0)))
(local (ts-launch-verify ts-tailbus-checked-busy-bit (ts-tailbus-scoring-busy-form) (ts-tailbus-scoring-busy-reference)))
(local (defthmd ts-tailbus-scoring-core-is-busy
 (implies (ts-head-clock-live-mac-p env) (equal (svex-eval (ts-control-core-busy-form) env) 1))
 :hints (("Goal" :use (ts-tailbus-checked-busy-bit)
   :in-theory (union-theories '(ts-tailbus-scoring-busy-form ts-tailbus-scoring-busy-reference ts-head-clock-live-mac-p
      ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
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

(local (defthmd ts-tailbus-head-edge
 (let ((first (ts-head-arithmetic-slot-env 0 pins prior)) (env (ts-head-arithmetic-slot-env n pins prior)) (p (nth n pins)))
  (implies (and (natp n) (< n 262144) (< n (len pins)) (ts-head-clock-live-mac-p first)
     (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0)
     (equal (svex-eval (ts-control-phase-form) first) 0))
   (and (bitp (car p)) (bitp (cadr p)) (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (ts-head-maximum-indexed-head-clock-is-live ts-head-maximum-sampler-is-idle-until-the-last-head-edge
     (:instance ts-tailbus-scoring-core-is-busy (env (ts-head-arithmetic-slot-env n pins prior)))
     (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
          (env (ts-head-arithmetic-slot-env n pins prior))))
   :in-theory (union-theories '((:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailbus-every-live-prefix-of-the-vocabulary-scan-supplies-the-serial-protocol-inputs
 (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 262144) (<= n (len pins)) (ts-head-clock-live-mac-p first)
      (equal (ts-head-clock-position first) 0) (ts-head-clock-uncanceled-window-p pins prior 0)
      (equal (svex-eval (ts-control-phase-form) first) 0))
    (ts-link-core-history-p (take n pins) prior)))
 :hints (("Goal" :induct (ts-tailbus-count n) :in-theory (union-theories '((:induction ts-tailbus-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-tailbus-previous (limit 262144)) (:instance ts-tailbus-head-edge (n (1- n)))
        (:instance ts-tailbus-extend-prefix (n (1- n))))
      :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(acl2::take-of-zero ts-link-core-history-p natp zp endp (:e zp) (:e endp) (:e consp) (:e equal))
       (theory 'minimal-theory)))))
(local (defthmd ts-tailbus-mass-phase-bounds
 (implies (and (natp n) (< n 2048))
  (and (unsigned-byte-p 4 (ts-mass-scan-phase-at n)) (not (equal (ts-mass-scan-phase-at n) 9))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead (acl2::size1 4) (acl2::size 2) (acl2::i n))
             (:instance ts-mass-scan-timeline-arithmetic))
   :in-theory (enable member-equal unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(local (defthmd ts-tailbus-mass-edge
 (let ((env (ts-head-arithmetic-slot-env n pins prior)) (p (nth n pins)))
  (implies (and (natp n) (< n 2048) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
    (and (bitp (car p)) (bitp (cadr p)) (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (ts-tailbus-mass-phase-bounds ts-mass-scan-indexed-edge-has-live-pins ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
     (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
          (env (ts-head-arithmetic-slot-env n pins prior))))
   :in-theory (union-theories '(ts-mass-scan-contacts-at (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailbus-every-live-prefix-of-the-mass-scan-supplies-the-serial-protocol-inputs
 (implies (and (natp n) (<= n 2048) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
   (ts-link-core-history-p (take n pins) prior))
 :hints (("Goal" :induct (ts-tailbus-count n) :in-theory (union-theories '((:induction ts-tailbus-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-tailbus-previous (limit 2048)) (:instance ts-tailbus-mass-edge (n (1- n)))
       (:instance ts-tailbus-extend-prefix (n (1- n))))
     :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(acl2::take-of-zero ts-link-core-history-p natp zp endp (:e zp) (:e endp) (:e consp) (:e equal))
       (theory 'minimal-theory)))))

(local (defthmd ts-tailbus-slot-env
 (equal (ts-head-arithmetic-slot-env n pins prior) (ts-mp-env-at n pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-mp-env-at ts-qn-env ts-last-indexed-slot-state-is-the-original-clock-state)
  (theory 'minimal-theory))))))
(local (defthmd ts-tailbus-one-pin
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior)) :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))
(local (defthmd ts-tailbus-clock-span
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
(local (defthmd ts-tailbus-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailbus-first-pin
 (equal (ts-row-edge-env (caar (ts-fb-ticks 4096 0 pins)) (cadar (ts-fb-ticks 4096 0 pins)) prior) (ts-mp-env-at 0 pins prior))
 :hints (("Goal" :expand ((ts-fb-ticks 4096 0 pins)) :in-theory (union-theories '(ts-tailbus-zero ts-mp-env-at ts-qn-env car-cons (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-tailbus-qualified-scan
 (let ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
     (ts-head-logit-frame-realizes-reference-normalization-p prior normalized tape))
   (ts-head-maximum-qualified-scan-p clears head prior)))
 :hints (("Goal" :use ((:instance ts-tailbus-clock-span (k 0) (n 4096)) (:instance ts-tailbus-clock-span (k 4096) (n 262144))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 4096 0 pins)) (pos 0))
   (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined (frame prior))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269378) (i 4097)) (:instance ts-tailbus-one-pin (i 4096))
   (:instance ts-range-tick-env (k 4096) (n 262144) (i 0)))
 :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-tailbus-first-pin ts-tailbus-slot-env ts-tailbus-zero
    (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailbus-take-ticks
 (implies (natp n) (equal (take n (ts-fb-ticks n k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))

(local (defthmd ts-tailbus-first-slot
 (equal (ts-head-arithmetic-slot-env 0 pins prior) (ts-row-edge-env (car (nth 0 pins)) (cadr (nth 0 pins)) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-tailbus-slot-env ts-mp-env-at ts-qn-env ts-tailbus-zero) (theory 'minimal-theory))))))
(local (defthmd ts-tailbus-both-scans
 (let* ((start (ts-row-replay clears frame)) (mass-start (ts-head-arithmetic-slot-state 262144 head start)))
  (implies (and (ts-head-maximum-qualified-scan-p clears head frame) (equal (len head) 262144) (equal (len mass) 2048)
       (equal (svex-eval (ts-control-phase-form) (ts-head-arithmetic-slot-env 0 head start)) 0)
       (ts-head-clock-uncanceled-window-p mass mass-start 0))
    (and (ts-link-core-history-p (take 262144 head) start) (ts-link-core-history-p (take 2048 mass) mass-start))))
 :hints (("Goal" :use ((:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head))
      (:instance ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum (head-pins head)
         (next-rst (car (nth 0 mass))) (next-rx (cadr (nth 0 mass))))
      (:instance ts-tailbus-every-live-prefix-of-the-vocabulary-scan-supplies-the-serial-protocol-inputs
         (n 262144) (pins head) (prior (ts-row-replay clears frame)))
      (:instance ts-tailbus-every-live-prefix-of-the-mass-scan-supplies-the-serial-protocol-inputs
         (n 2048) (pins mass) (prior (ts-head-arithmetic-slot-state 262144 head (ts-row-replay clears frame)))
         (best (ts-head-maximum-model-rows 512 frame 0))))
   :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-tailbus-first-slot (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailbus-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(defthmd ts-tailbus-the-264192-vocabulary-and-mass-clocks-supply-the-protocol-inputs-before-the-draw
 (let ((start (ts-mp-state-at 4096 pins prior)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior normalized tape)
      (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 4096 pins prior)) 0))
    (ts-link-core-history-p (ts-fb-ticks 264192 4096 pins) start)))
 :hints (("Goal" :use (ts-tailbus-qualified-scan
     (:instance ts-tailbus-clock-span (k 0) (n 4096)) (:instance ts-tailbus-clock-span (k 4096) (n 262144))
     (:instance ts-tailbus-clock-span (k 266240) (n 2048))
     (:instance ts-range-tick-env (k 4096) (n 262144) (i 0))
     (:instance ts-tailbus-both-scans (clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins))
       (mass (ts-fb-ticks 2048 266240 pins)) (frame prior))
     (:instance ts-tailbus-join-ticks (a 262144) (b 2048) (k 4096))
     (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
       (a (ts-fb-ticks 262144 4096 pins)) (b (ts-fb-ticks 2048 266240 pins)) (prior (ts-mp-state-at 4096 pins prior))))
   :in-theory (union-theories '(ts-tailbus-zero ts-tailbus-slot-env ts-tailbus-take-ticks (:e natp) (:e <) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailbus-physical-clear
 (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 690146 pins prior)
      (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 24 4 pos ram tape) tape)
      (ts-src-input-vector-agrees-p 55 prior (ts-fj-layer-state 24 4 pos ram tape) tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 pins) prior))
   (ts-head-entry-clear-at-position-p (ts-mp-env-at 420768 pins prior) 0))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 420768))
     (:instance ts-tailframe-the-first-420768-clocks-deliver-the-normalized-trained-vocabulary-input (q (nth 420768 pins)))
     (:instance ts-clearing-the-entry-state-sets-the-logit-clear-condition (limit pos) (env (ts-mp-env-at 420768 pins prior))))
   :in-theory (union-theories '(ts-mp-env-at (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailbus-original-phase
 (let* ((launched (ts-row-state-after launch-prior (list rst rx))) (start (ts-row-replay body-prefix launched))
        (to-score (append body-prefix (ts-fb-ticks 424864 0 raw))))
  (implies (and (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
       (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score)
       (ts-run-contacts-p to-score launched))
    (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0)))
 :hints (("Goal" :use ((:instance ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
      (prior launch-prior) (pins (append body-prefix (ts-fb-ticks 424864 0 raw))) (q (nth 424864 raw)))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 424864) (pins raw)
       (prior (ts-row-replay body-prefix (ts-row-state-after launch-prior (list rst rx))))))
   :expand ((:free (p st) (ts-mp-state-at 0 p st)))
   :in-theory (union-theories '(ts-head-logit-replay-of-appended-history ts-mp-env-at (:e natp) (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailbus-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-tailbus-the-scoring-interval-of-the-fifth-layer-supplies-the-protocol-inputs
 (let ((before (ts-fj-layer-state 24 4 pos ram tape)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 690146 raw start)
     (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
    (ts-link-core-history-p (ts-fb-ticks 264192 424864 raw) (ts-mp-state-at 424864 raw start))))
 :hints (("Goal" :use ((:instance ts-tailbus-physical-clear (pins raw) (prior start))
       (:instance ts-tailframe-the-first-420768-clocks-deliver-the-normalized-trained-vocabulary-input (pins raw) (prior start))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 420768) (pins raw) (prior start))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 420768) (n 269378) (pins raw) (prior start))
       (:instance ts-tailbus-the-264192-vocabulary-and-mass-clocks-supply-the-protocol-inputs-before-the-draw
           (pins (nthcdr 420768 raw)) (prior (ts-mp-state-at 420768 raw start))
           (normalized (ts-head-logit-reference-normalization pos
             (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape) tape))))
    :in-theory (union-theories '(ts-tailbus-shift-ticks ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailbus-an-accepted-step-supplies-all-post-launch-protocol-inputs-for-the-trained-token-and-generator-successor
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (launch-prior (ts-row-replay serial-prefix reset))
        (launched (ts-row-state-after launch-prior (list rst rx))) (start (ts-row-replay body-prefix launched))
        (prefix (append serial-prefix (cons (list rst rx) body-prefix))) (to-score (append body-prefix (ts-fb-ticks 424864 0 raw)))
        (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset))
        (cross (ts-mp-env-at 690145 raw start)) (after (ts-mp-state-at 690146 raw start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
      (unsigned-byte-p 7 pos)
      (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
      (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
      (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score) (ts-run-contacts-p to-score launched))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
         (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 689056 raw start))))))
 :hints (("Goal" :use (ts-tailserial-the-trained-token-and-generator-successor-need-no-pre-scoring-protocol-assumptions-after-the-accepted-step
       (:instance ts-tailbus-original-phase (launch-prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
       (:instance ts-tailbus-the-scoring-interval-of-the-fifth-layer-supplies-the-protocol-inputs (start
         (ts-row-replay body-prefix (ts-row-state-after (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))) (list rst rx))))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
