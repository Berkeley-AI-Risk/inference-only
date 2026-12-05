; Connect the full final layer tail and original serial history to the sampled token and stored generator successor.
(in-package "SV")
(include-book "fitted-trained-attention-output-to-gates-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-tailframe-first-clear
 (equal (ts-mp-env-at 0 (ts-fb-ticks 8 0 pins) prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-fb-ticks 8 0 pins) (:free (p) (ts-mp-state-at 0 p prior))
            (:free (x xs) (nth 0 (cons x xs))))
    :in-theory (union-theories '(ts-mp-env-at car-cons (:e zp) (:e endp) (:e consp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailframe-start-coordinate
 (and (equal (ts-midrms-coordinate 90 0 0 pos pos) (ts-nc-coordinate 90 0 0 0 pos pos))
      (implies (unsigned-byte-p 7 pos) (ts-nc-site-p 90 0 0 pos pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-coordinate ts-nc-site-p
    (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-tailframe-window
 (let ((clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 656 pins prior)
     (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior))
    (ts-join-window-p pos clear chunks scale (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins)
       (ts-fb-ticks 101 554 pins) (nth 655 pins) prior)))
 :hints (("Goal" :use (ts-tailframe-start-coordinate ts-fin-the-head-normalization-prefix-is-on-the-first-656-original-edges)
   :in-theory (union-theories '(ts-tailframe-first-clear ts-join-window-p ts-nc-entry-p ts-pc-normalization-pins-p ts-nc-aligned-p ts-tailroot-state-p
       (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailframe-record-starts-at-the-source-pin
 (equal (ts-ret-first-pin (ts-fin-gain-record pins)) (nth 0 pins))
 :hints (("Goal" :expand ((ts-fb-ticks 18 0 pins) (:free (a b c) (binary-append (cons a b) c)))
   :in-theory (union-theories '(ts-ret-first-pin ts-fin-gain-record ts-nw-prep car-cons cdr-cons (:e zp) (:e car) (:e consp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailframe-first-gain-pin
 (equal (ts-ret-next-pin (ts-fin-gain-rows 64 656 pins) q) (nth 656 pins))
 :hints (("Goal" :expand ((ts-fin-gain-rows 64 656 pins))
    :in-theory (union-theories '(ts-ret-next-pin ts-tailframe-record-starts-at-the-source-pin acl2::nth-of-nthcdr car-cons (:e nfix) (:e zp) (:e binary-+) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailframe-the-trained-final-normalizer-supplies-the-physical-vocabulary-frame-and-clear-entry
 (let ((frame (ts-mp-state-at 10384 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 10384 pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior ram tape))
    (and (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
         (equal (ts-body-state (ts-qn-env q frame)) (ts-clearing-entry pos)))))
 :hints (("Goal" :use (ts-fin-the-head-normalization-prefix-is-on-the-first-656-original-edges ts-tailframe-window
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656))
     ts-tailroot-one-trained-normalizer-entry-supplies-all-10384-square-sum-root-and-gain-clocks
     (:instance ts-fin-all-final-gain-records-execute-on-the-original-152-clock-rows (n 64) (k 656))
     (:instance ts-join-the-656-clock-prefix-supplies-all-numerical-gain-loop-hypotheses
       (clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins))
      (read (nth 528 pins)) (hold (nth 529 pins)) (issue (nth 530 pins)) (digits (ts-fb-ticks 22 531 pins))
      (terminal (nth 553 pins)) (held (ts-fb-ticks 101 554 pins)) (store (nth 655 pins))
       (records (ts-fin-gain-rows 64 656 pins)) (future q))
     (:instance ts-ref-a-reached-final-normalization-frame-realizes-the-original-trained-model
       (prior (ts-mp-state-at 656 pins prior)) (records (ts-fin-gain-rows 64 656 pins)) (future q))
     (:instance ts-ret-all-sixty-four-trained-normalization-results-reach-the-vocabulary-frame
       (prior (ts-mp-state-at 656 pins prior)) (records (ts-fin-gain-rows 64 656 pins)) (future q) (probe 0)))
    :in-theory (union-theories '(ts-fin-gain-ready-p ts-mp-env-at ts-tailframe-first-gain-pin ts-clearing-entry
       (:e natp) (:e <) (:e binary-*) (:e binary-+) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tailframe-the-first-410384-clocks-produce-the-trained-last-layer-and-its-normalization-entry
 (let* ((before (ts-fj-layer-state 24 4 pos ram tape)) (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (after (ts-mp-state-at 410384 pins prior)))
   (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 410384 pins prior)
        (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 pins) prior))
    (and (ts-ref-x-ram-agrees-p after out tape)
         (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 410384 pins) after))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 410384) (i 312080))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 312080) (n 98304))
       (:instance ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates
           (ell 4) (limit pos) (q (nth 312080 pins)))
       (:instance ts-tailout-the-trained-gate-vector-and-residual-supply-the-final-normalizer-on-the-original-clock
           (pins (nthcdr 312080 pins)) (prior (ts-mp-state-at 312080 pins prior))))
   :in-theory (union-theories '(ts-tailgate-output-p ts-midrms-domain ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       acl2::nth-of-nthcdr (:e nfix) (:e member-equal) (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tailframe-the-first-420768-clocks-deliver-the-normalized-trained-vocabulary-input
 (let* ((before (ts-fj-layer-state 24 4 pos ram tape)) (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (frame (ts-mp-state-at 420768 pins prior)))
   (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 420768 pins prior)
        (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 pins) prior))
     (and (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos out tape) tape)
          (equal (ts-body-state (ts-qn-env q frame)) (ts-clearing-entry pos)))))
 :hints (("Goal" :use (ts-tailframe-the-first-410384-clocks-produce-the-trained-last-layer-and-its-normalization-entry
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 420768) (i 410384))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 410384) (n 10384))
      (:instance ts-tailframe-the-trained-final-normalizer-supplies-the-physical-vocabulary-frame-and-clear-entry
        (pins (nthcdr 410384 pins)) (prior (ts-mp-state-at 410384 pins prior))
        (ram (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
     (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))
(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))
(local (defthmd ts-tailframe-prefix-to-draw
 (let ((head-prefix (append prefix (ts-fb-ticks 420768 0 raw))))
  (and (equal (append head-prefix (ts-fb-ticks 268288 0 (nthcdr 420768 raw))) (append prefix (ts-fb-ticks 689056 0 raw)))
       (equal (ts-row-replay head-prefix prior) (ts-mp-state-at 420768 raw (ts-row-replay prefix prior)))))
 :hints (("Goal" :use ((:instance ts-tailframe-join (k 0) (a 420768) (b 268288) (pins raw))
     (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 420768) (pins raw) (prior (ts-row-replay prefix prior))))
   :in-theory (union-theories '(ts-tailframe-append-associative ts-tailframe-shift-ticks ts-head-logit-replay-of-appended-history ts-tailframe-zero
       (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailframe-physical-clear
 (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 690146 pins prior)
      (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 24 4 pos ram tape) tape)
      (ts-src-input-vector-agrees-p 55 prior (ts-fj-layer-state 24 4 pos ram tape) tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 pins) prior))
   (ts-head-entry-clear-at-position-p (ts-mp-env-at 420768 pins prior) 0))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 420768))
     (:instance ts-tailframe-the-first-420768-clocks-deliver-the-normalized-trained-vocabulary-input (q (nth 420768 pins)))
     (:instance ts-clearing-the-entry-state-sets-the-logit-clear-condition (limit pos) (env (ts-mp-env-at 420768 pins prior))))
   :in-theory (union-theories '(ts-mp-env-at (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailframe-the-entire-690146-clock-tail-writes-the-trained-token-and-the-exact-random-generator-successor
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset))
        (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset))
        (cross (ts-mp-env-at 690145 raw start)) (after (ts-mp-state-at 690146 raw start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset) (unsigned-byte-p 7 pos)
      (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
      (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
         (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 689056 raw start))))))
 :hints (("Goal" :use ((:instance ts-tailframe-prefix-to-draw (prior (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 420768) (pins raw) (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 420768) (n 269378) (pins raw) (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-tailframe-physical-clear (pins raw) (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-tailframe-the-first-420768-clocks-deliver-the-normalized-trained-vocabulary-input (pins raw) (prior (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-last-the-serial-seed-and-trained-scores-determine-the-tape-write-and-the-next-generator-on-the-original-clock
       (ram (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
       (prefix (append prefix (ts-fb-ticks 420768 0 raw))) (pins (nthcdr 420768 raw))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
