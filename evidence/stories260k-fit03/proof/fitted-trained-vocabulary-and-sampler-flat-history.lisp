; Link the exact token, successor and configured seed to a flat 269,378-clock numerical output history.
(in-package "SV")
(include-book "fitted-trained-output-projection-flat-data" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-last-tick-order
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n))))))

(local (defthmd ts-last-tick-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))

(defthmd ts-last-live-interval
 (implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
  (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
  :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ts-clearing-clock-pins-p endp natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-last-tick-order (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ k n)) (i k)))
    :expand ((ts-fb-ticks n k pins) (:free (p ps) (ts-clearing-clock-pins-p (cons p ps) (ts-mp-state-at k pins prior))))
    :in-theory (union-theories '(ts-last-tick-next ts-qn-bits-p ts-qn-env ts-mp-env-at car-cons cdr-cons endp natp posp zp (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-fb-ticks ts-clearing-clock-pins-p natp zp (:e zp) (:e endp)) (theory 'minimal-theory)))))




(local (defun ts-last-count (n) (if (zp n) 0 (1+ (ts-last-count (1- n))))))
(defthmd ts-last-indexed-slot-state-is-the-original-clock-state
 (equal (ts-head-arithmetic-slot-state n pins prior) (ts-mp-state-at n pins prior))
 :hints (("Goal" :induct (ts-last-count n) :in-theory (union-theories '((:induction ts-last-count) ts-mp-state-at ts-head-arithmetic-slot-state zp)
     (theory 'minimal-theory)))))
(local (defthmd ts-last-slot-env
 (equal (ts-head-arithmetic-slot-env n pins prior) (ts-mp-env-at n pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-mp-env-at ts-qn-env ts-last-indexed-slot-state-is-the-original-clock-state)
  (theory 'minimal-theory))))))
(local (defthmd ts-last-tick-normalized
 (equal (ts-row-state-after prior (list (car p) (cadr p))) (ts-row-state-after prior p))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(local (defthmd ts-last-one-pin
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior)) :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))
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


(local (defthmd ts-last-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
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
(defun ts-last-observed-words (pins prior)
  (let ((env (ts-mp-env-at 268288 pins prior)))
     (list (svex-eval (ts-draw-state-low) env) (svex-eval (ts-draw-state-high) env))))
(defun ts-last-ready-p (pins prior)
 (let ((words (ts-last-observed-words pins prior)))
  (and (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 4096 pins prior)) 0)
       (unsigned-byte-p 64 (car words)) (unsigned-byte-p 64 (cadr words)))))
(local (defthmd ts-last-issue-env
 (equal (ts-row-edge-env (car (nth i pins)) (cadr (nth i pins)) (ts-mp-state-at i pins prior)) (ts-mp-env-at i pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at ts-qn-env) (theory 'minimal-theory))))))
(defthmd ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)) (mass (ts-fb-ticks 2048 266240 pins))
        (draw (nth 268288 pins)) (rotate (nth 268289 pins)) (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior))
    (and (ts-join-score-clocks-p clears head prior)
         (ts-join-sampling-clocks-p clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product cdf)
         (equal (ts-cdf-generator-words clears head prior mass (car draw) (cadr draw)) (ts-last-observed-words pins prior))
         (equal (ts-head-arithmetic-slot-env 1023 cdf (ts-cdf-selection-entry clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product)) (ts-mp-env-at 269377 pins prior))
         (equal (ts-head-arithmetic-slot-state 1024 cdf (ts-cdf-selection-entry clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product)) (ts-mp-state-at 269378 pins prior)))))
 :hints (("Goal" :use (ts-last-draw-clocks (:instance ts-last-clock-span (k 0) (n 4096))
   (:instance ts-last-clock-span (k 4096) (n 262144))
   (:instance ts-last-clock-span (k 266240) (n 2048))
   (:instance ts-last-clock-span (k 268290) (n 64))
   (:instance ts-last-clock-span (k 268354) (n 1024))
    (:instance ts-range-tick-env (k 4096) (n 262144) (i 0)) (:instance ts-range-tick-env (k 268354) (n 1024) (i 1023)))
   :in-theory (union-theories '(ts-last-zero ts-last-ready-p ts-last-observed-words ts-join-score-clocks-p ts-join-sampling-clocks-p
      ts-cdf-draw-entry ts-cdf-product-entry ts-cdf-selection-entry ts-cdf-generator-words ts-last-slot-env ts-last-issue-env car-cons cdr-cons
      (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-last-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-last-stored-word (name prior)
 (4vec-concat 64 (svex-env-lookup (s14-public-register-key (cons "sampler" name)) prior) 0))
(local (defthmd ts-last-read-word
 (implies (ts-head-weight-path-compatible-p (cons "sampler" name))
   (equal (svex-eval (ts-draw-register-form name) (ts-qn-env p prior)) (ts-last-stored-word name prior)))
 :hints (("Goal" :use ((:instance ts-last-old-register-lookup (path (cons "sampler" name))))
   :in-theory (union-theories '(ts-last-stored-word ts-draw-register-form ts-add-reg s14-public-limit-term
    ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e ts-head-weight-path-compatible-p) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-last-stored-generator (prior)
 (list (ts-last-stored-word "state_lo" prior) (ts-last-stored-word "state_hi" prior)))
(defun ts-last-stored-seed (prior)
 (list (ts-last-stored-word "seed_lo" prior) (ts-last-stored-word "seed_hi" prior)))
(local (defthmd ts-last-stored-words
 (and (equal (ts-rng-current-words (ts-qn-env p prior)) (ts-last-stored-generator prior))
      (equal (ts-rng-configured-words (ts-qn-env p prior)) (ts-last-stored-seed prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-rng-current-words ts-rng-configured-words ts-last-stored-seed ts-last-stored-generator
     ts-draw-state-low ts-draw-state-high ts-last-read-word (:e ts-head-weight-path-compatible-p) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-last-slot-words
 (and (equal (ts-rng-current-words (ts-head-arithmetic-slot-env i pins prior)) (ts-last-stored-generator (ts-head-arithmetic-slot-state i pins prior)))
      (equal (ts-rng-configured-words (ts-head-arithmetic-slot-env i pins prior)) (ts-last-stored-seed (ts-head-arithmetic-slot-state i pins prior))))
 :hints (("Goal" :use ((:instance ts-last-stored-words (p (nth i pins)) (prior (ts-head-arithmetic-slot-state i pins prior))))
    :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-qn-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-last-exact-first-clear-pin
 (equal (ts-row-edge-env (caar (ts-fb-ticks 4096 0 pins)) (cadar (ts-fb-ticks 4096 0 pins)) prior) (ts-mp-env-at 0 pins prior))
 :hints (("Goal" :expand ((ts-fb-ticks 4096 0 pins)) :in-theory (union-theories '(ts-last-zero ts-mp-env-at ts-qn-env car-cons (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-last-head-entry
 (let ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
     (ts-head-logit-frame-realizes-reference-normalization-p prior normalized tape))
   (ts-head-maximum-qualified-scan-p clears head prior)))
 :hints (("Goal" :use ((:instance ts-last-clock-span (k 0) (n 4096)) (:instance ts-last-clock-span (k 4096) (n 262144))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 4096 0 pins)) (pos 0))
   (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined (frame prior))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269378) (i 4097)) (:instance ts-last-one-pin (i 4096))
   (:instance ts-range-tick-env (k 4096) (n 262144) (i 0)))
 :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-last-exact-first-clear-pin ts-last-slot-env ts-last-zero
    (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-last-qualified-scan
 (let* ((clears (ts-fb-ticks 4096 0 pins)) (head (ts-fb-ticks 262144 4096 pins)) (mass (ts-fb-ticks 2048 266240 pins))
        (draw (nth 268288 pins)) (rotate (nth 268289 pins)) (product (ts-fb-ticks 64 268290 pins)) (cdf (ts-fb-ticks 1024 268354 pins)))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
     (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-head-logit-reference-normalization pos ram tape) tape))
   (ts-cdf-complete-scan-p clears head prior mass (car draw) (cadr draw) (car rotate) (cadr rotate) product cdf pos ram tape)))
 :hints (("Goal" :use (ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
       (:instance ts-last-head-entry (normalized (ts-head-logit-reference-normalization pos ram tape))))
   :in-theory (union-theories '(ts-join-sampling-clocks-p ts-cdf-complete-scan-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-last-seed-at-draw
 (let ((p (nth 268288 pins)) (s (ts-mp-state-at 268288 pins prior)))
 (equal (ts-rng-configured-words (ts-row-edge-env (car p) (cadr p) s)) (ts-last-stored-seed s)))
 :hints (("Goal" :use ((:instance ts-last-stored-words (p (nth 268288 pins)) (prior (ts-mp-state-at 268288 pins prior))))
    :in-theory (union-theories '(ts-qn-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-last-one-flat-vocabulary-and-sampler-history-writes-the-trained-token-and-exact-generator-successor
 (let* ((cross (ts-mp-env-at 269377 pins prior)) (after (ts-mp-state-at 269378 pins prior))
        (draw (ts-mp-state-at 268288 pins prior)) (scores (ts-head-maximum-reference-score-vector pos ram tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (and (ts-nc-live-window-p 269378 pins prior) (ts-last-ready-p pins prior)
      (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p prior (ts-head-logit-reference-normalization pos ram tape) tape))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
       (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table (ts-last-observed-words pins prior)))
       (equal (ts-last-stored-seed after) (ts-last-stored-seed draw)))))
 :hints (("Goal" :use (ts-last-qualified-scan ts-last-seed-at-draw ts-last-the-original-269378-clock-history-supplies-the-entire-vocabulary-and-sampling-schedule
     (:instance ts-turn-the-trained-vocabulary-scan-writes-the-token-and-leaves-the-specified-successor (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (frame prior) (mass-pins (ts-fb-ticks 2048 266240 pins))
      (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins))) (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
      (product-pins (ts-fb-ticks 64 268290 pins)) (cdf-pins (ts-fb-ticks 1024 268354 pins)))
     (:instance ts-last-clock-span (k 0) (n 4096)) (:instance ts-last-clock-span (k 4096) (n 262144)) (:instance ts-last-clock-span (k 266240) (n 2048)))
  :in-theory (union-theories '(ts-cdf-draw-entry ts-last-zero ts-last-slot-words (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (include-book "std/lists/take" :dir :system))
(local (defthmd ts-last-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-last-take-ticks
 (implies (natp n) (equal (take n (ts-fb-ticks n k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))
(local (defthmd ts-last-history-to-draw
 (equal (ts-rng-observed-history-to-draw prefix (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins) (ts-fb-ticks 2048 266240 pins))
        (append prefix (ts-fb-ticks 268288 0 pins)))
 :hints (("Goal" :use ((:instance ts-last-join-ticks (k 4096) (a 262144) (b 2048)) (:instance ts-last-join-ticks (k 0) (a 4096) (b 264192)))
 :in-theory (union-theories '(ts-rng-observed-history-to-draw ts-last-take-ticks (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-last-recorded-draw
 (equal (ts-cdf-generator-words (ts-fb-ticks 4096 0 pins) (ts-fb-ticks 262144 4096 pins) prior (ts-fb-ticks 2048 266240 pins)
       (car (nth 268288 pins)) (cadr (nth 268288 pins))) (ts-last-observed-words pins prior))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 4096) (k 0))
     (:instance ts-range-tick-state (k 4096) (n 262144) (i 262144)) (:instance ts-range-tick-state (k 266240) (n 2048) (i 2048)))
  :in-theory (union-theories '(ts-cdf-generator-words ts-cdf-draw-entry ts-last-zero ts-last-indexed-slot-state-is-the-original-clock-state
    ts-last-observed-words ts-last-issue-env (:e natp) (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay prefix reset)) (to-draw (append prefix (ts-fb-ticks 268288 0 pins)))
        (words (ts-last-observed-words pins frame)))
  (implies (and (bitp first-rx) (ts-link-core-history-p to-draw reset))
    (and (equal words (ts-history-words-from-reset to-draw reset)) (ts-rng-words-p words))))
 :hints (("Goal" :use ((:instance ts-history-the-serial-protocol-recovers-the-draw-words-from-the-entire-reset-prefix (before-frame prefix)
     (clears (ts-fb-ticks 4096 0 pins)) (head-pins (ts-fb-ticks 262144 4096 pins)) (mass-pins (ts-fb-ticks 2048 266240 pins))
     (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))))
  :in-theory (union-theories '(ts-last-recorded-draw ts-last-history-to-draw ts-range-length (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-last-the-serial-seed-and-trained-scores-determine-the-tape-write-and-the-next-generator-on-the-original-clock
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay prefix reset)) (to-draw (append prefix (ts-fb-ticks 268288 0 pins)))
        (words (ts-history-words-from-reset to-draw reset)) (cross (ts-mp-env-at 269377 pins frame)) (after (ts-mp-state-at 269378 pins frame))
        (scores (ts-head-maximum-reference-score-vector pos ram tape)) (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (and (bitp first-rx) (ts-link-core-history-p to-draw reset) (ts-nc-live-window-p 269378 pins frame)
       (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins frame) 0)
       (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 4096 pins frame)) 0)
       (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
       (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
       (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 268288 pins frame))))))
 :hints (("Goal" :use (ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
    (:instance ts-last-one-flat-vocabulary-and-sampler-history-writes-the-trained-token-and-exact-generator-successor
      (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (union-theories '(ts-last-ready-p ts-rng-words-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
