; Join the trained tape write and the successor generator to one serial pin history through the commit edge.
(in-package "SV")
(include-book "fitted-sample-selection-generator-advance" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defthmd ts-turn-the-threshold-multiplication-retains-the-generator-and-configured-seed
 (let* ((first (ts-row-edge-env (caar history) (cadar history) prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
  (implies (and (equal (+ k (len history)) 64) (ts-product-clock-ready-p k total word work first)
       (ts-head-clock-uncanceled-window-p history prior pos))
    (and (equal (ts-rng-current-words after) (ts-rng-current-words first))
         (equal (ts-rng-configured-words after) (ts-rng-configured-words first)))))
  :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
           :in-theory (union-theories '((:induction ts-product-clock-run-induction)
                                        endp len car-cons cdr-cons (:e consp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr history)))
           :use (ts-product-clock-live-window-supplies-pins-and-next-cancellation
                 ts-product-clock-next-index-and-shift-remain-in-range

                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
                 (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (if (consp (cdr history)) (caadr history) next-rst))
                            (next-rx (if (consp (cdr history)) (cadadr history) next-rx)))
                 (:instance ts-turn-a-live-sampler-clock-holds-the-generator-until-the-final-cross
                     (phase 7) (rst (caar history)) (rx (cadar history))
                     (next-rst (if (consp (cdr history)) (caadr history) next-rst))
                     (next-rx (if (consp (cdr history)) (cadadr history) next-rx))))
           :expand ((ts-row-replay history prior)
                    (ts-row-replay (cdr history) (ts-row-state-after prior (car history)))
)
           :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p
                                        (:e member-equal) ts-product-clock-logtail-one-is-floor-half
                                        unsigned-byte-p integer-range-p posp natp zp endp len
                                        acl2::nfix-when-natp (:type-prescription len)
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        fix-of-number unicity-of-0 car-cons cdr-cons
                                        (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal)
                                        (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(ts-product-clock-ready-p unsigned-byte-p integer-range-p
                                        len endp (:e integerp) (:e consp) (:e expt) (:e equal) (:e <)
                                        fix-of-number unicity-of-0)
                                      (theory 'minimal-theory)))))



(defthmd ts-turn-forming-the-random-draw-preserves-both-word-pairs
 (let* ((first (ts-row-edge-env rst rx prior)) (mid (ts-row-state-after prior (list rst rx)))
       (rotate (ts-row-edge-env rotate-rst rotate-rx mid))
       (after (ts-row-edge-env next-rst next-rx (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))))
  (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx) (ts-control-live-phase-p 5 t first)
    (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) first)) (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) first))
    (equal (svex-eval (ts-control-cancel-form) rotate) 0))
   (and (equal (ts-rng-current-words after) (ts-rng-current-words first))
        (equal (ts-rng-configured-words after) (ts-rng-configured-words first)))))
 :hints (("Goal" :use ((:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word (next-rst rotate-rst) (next-rx rotate-rx))
      (:instance ts-turn-a-live-sampler-clock-holds-the-generator-until-the-final-cross (phase 5) (next-rst rotate-rst) (next-rx rotate-rx))
      (:instance ts-turn-a-live-sampler-clock-holds-the-generator-until-the-final-cross (phase 6) (rst rotate-rst) (rx rotate-rx)
       (prior (ts-row-state-after prior (list rst rx))))) :in-theory (union-theories '(ts-control-live-phase-p
       ts-cdf-draw-history-reaches-the-product (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-turn-threshold-and-selection-advance-the-entering-words-once
 (let* ((first (ts-row-edge-env (caar product-pins) (cadar product-pins) prior)) (selection (ts-row-replay product-pins prior))
        (after (ts-head-arithmetic-slot-env 1024 cdf-pins selection)))
  (implies (and (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins prior 0)
       (ts-product-clock-ready-p 0 total word 0 first) (<= 1024 (len cdf-pins))
       (ts-head-clock-uncanceled-window-p cdf-pins selection 0) (ts-rng-words-p (ts-rng-current-words first)))
    (and (equal (ts-rng-current-words after) (acl2::ts-advance (ts-rng-current-words first)))
         (equal (ts-rng-configured-words after) (ts-rng-configured-words first)))))
 :hints (("Goal" :use ((:instance ts-turn-the-threshold-multiplication-retains-the-generator-and-configured-seed
       (history product-pins) (k 0) (work 0) (pos 0) (next-rst (car (nth 0 cdf-pins))) (next-rx (cadr (nth 0 cdf-pins))))
     (:instance ts-product-clock-initialized-window-reaches-reference-target (history product-pins)
       (next-rst (car (nth 0 cdf-pins))) (next-rx (cadr (nth 0 cdf-pins))))
     (:instance ts-turn-the-1024-clock-selection-advances-the-original-generator-exactly-once (pins cdf-pins) (prior (ts-row-replay product-pins prior))
       (target (acl2::ts-target word total))))
    :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-cdf-clock-initial-slot
          (:e ts-cdf-clock-phase-at) (:e ts-cdf-clock-row-at) fix-of-number unicity-of-0 (:type-prescription len) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-turn-from-the-draw-to-the-committed-token-the-generator-advances-once
 (let* ((first (ts-row-edge-env rst rx prior)) (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after prior (list rst rx))))
        (product (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))
        (selection (ts-row-replay product-pins product))
        (after (ts-head-arithmetic-slot-env 1024 cdf-pins selection)))
   (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
      (ts-control-live-phase-p 5 t first) (equal (svex-eval (ts-control-cancel-form) rotate) 0)
      (ts-rng-words-p (ts-rng-current-words first)) (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) first))
      (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins product 0)
      (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins selection 0))
     (and (equal (ts-rng-current-words after) (acl2::ts-advance (ts-rng-current-words first)))
          (equal (ts-rng-configured-words after) (ts-rng-configured-words first)))))
 :hints (("Goal" :use (ts-cdf-draw-initializes-a-ready-product
     (:instance ts-turn-forming-the-random-draw-preserves-both-word-pairs (next-rst (caar product-pins)) (next-rx (cadar product-pins)))
     (:instance ts-turn-threshold-and-selection-advance-the-entering-words-once
       (prior (ts-row-replay (ts-cdf-draw-history rst rx rotate-rst rotate-rx) prior))
       (total (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env rst rx prior)))
       (word (acl2::ts-draw (ts-rng-current-words (ts-row-edge-env rst rx prior))))))
    :in-theory (union-theories '(ts-rng-current-words ts-rng-words-p car-cons cdr-cons (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-turn-the-trained-vocabulary-scan-writes-the-token-and-leaves-the-specified-successor
 (let* ((selection (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins selection)) (after (ts-head-arithmetic-slot-env 1024 cdf-pins selection))
        (draw (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos ram tape)) (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins pos ram tape)
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-rng-current-words after)) (acl2::ts-sample scores table words))
         (equal (ts-rng-configured-words after) (ts-rng-configured-words draw)))))
 :hints (("Goal" :use (ts-cdf-last-cross-commits-the-executable-sampled-token-to-tape
     (:instance ts-turn-from-the-draw-to-the-committed-token-the-generator-advances-once (prior (ts-cdf-draw-entry clears head-pins frame mass-pins)))
     (:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample (next-rst rst) (next-rx rx))
     (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample (next-rst rst) (next-rx rx)))
    :in-theory (union-theories '(ts-cdf-complete-scan-p ts-control-live-phase-p ts-cdf-selection-entry ts-cdf-product-entry
       ts-cdf-draw-history-reaches-the-product ts-cdf-draw-entry ts-cdf-generator-words ts-rng-current-words ts-rng-words-p
       acl2::ts-sample car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-turn-history-through-commit (to-draw rst rx rotate-rst rotate-rx product-pins cdf-pins)
 (append to-draw (ts-cdf-draw-history rst rx rotate-rst rotate-rx) product-pins (take 1024 cdf-pins)))
(local (defthmd ts-turn-a-qualified-history-qualifies-its-prefix
 (implies (ts-link-core-history-p (append prefix suffix) prior) (ts-link-core-history-p prefix prior))
 :hints (("Goal" :induct (ts-link-core-rows prefix prior)
   :expand ((binary-append prefix suffix) (ts-link-core-history-p (binary-append prefix suffix) prior) (ts-link-core-history-p prefix prior))
   :in-theory (union-theories '((:induction ts-link-core-rows) ts-link-core-history-p binary-append
       endp car-cons cdr-cons (:e consp) (:e endp)) (theory 'minimal-theory))))))
(local (defthmd ts-turn-the-head-and-sampler-supply-the-replay-lengths
 (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
      (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (<= 262144 (len head-pins)) (<= 2048 (len mass-pins))))
 :hints (("Goal" :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-history-sampler-clocks-p) (theory 'minimal-theory))))))
(local (defthmd ts-turn-the-serial-word-widths-complete-the-numerical-scan
 (let ((first (ts-head-arithmetic-slot-env 0 head-pins (ts-row-replay clears frame))))
  (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame) (equal (svex-eval (ts-control-phase-form) first) 0)
      (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
      (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins)
      (ts-rng-words-p (ts-cdf-generator-words clears head-pins frame mass-pins rst rx)))
   (ts-cdf-complete-scan-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins pos ram tape)))
 :hints (("Goal" :in-theory (union-theories '(ts-cdf-complete-scan-p ts-history-sampler-clocks-p ts-rng-words-p
          ts-cdf-generator-words car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-turn-from-the-same-serial-history-the-tape-write-and-generator-are-the-reference-sampler-pair
 (let* ((start (ts-row-state-after powerup (list 0 first-rx))) (frame (ts-row-replay before-frame start))
        (to-draw (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
        (history (ts-turn-history-through-commit to-draw rst rx rotate-rst rotate-rx product-pins cdf-pins))
        (words (ts-history-words-from-reset to-draw start))
        (selection (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins selection)) (after (ts-head-arithmetic-slot-env 1024 cdf-pins selection))
        (first (ts-head-arithmetic-slot-env 0 head-pins (ts-row-replay clears frame)))
        (scores (ts-head-maximum-reference-score-vector pos ram tape)) (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (and (bitp first-rx) (ts-link-core-history-p history start)
       (ts-head-maximum-qualified-scan-p clears head-pins frame) (equal (svex-eval (ts-control-phase-form) first) 0)
       (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
       (ts-history-sampler-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
    (and (equal (ts-tx-observed-wire history start) (car (ts-link-from-reset (ts-link-core-rows history start))))
         (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-rng-current-words after)) (acl2::ts-sample scores table words)))))
 :hints (("Goal" :use ((:instance ts-turn-a-qualified-history-qualifies-its-prefix (prior (ts-row-state-after powerup (list 0 first-rx)))
      (prefix (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
      (suffix (append (ts-cdf-draw-history rst rx rotate-rst rotate-rx) product-pins (take 1024 cdf-pins))))
    ts-history-the-serial-protocol-recovers-the-draw-words-from-the-entire-reset-prefix
    (:instance ts-turn-the-head-and-sampler-supply-the-replay-lengths (frame (ts-row-replay before-frame (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-turn-the-serial-word-widths-complete-the-numerical-scan (frame (ts-row-replay before-frame (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-turn-the-trained-vocabulary-scan-writes-the-token-and-leaves-the-specified-successor (frame (ts-row-replay before-frame (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-link-every-physical-seed-action-and-wire-bit-follow-the-independent-protocol (pins
      (ts-turn-history-through-commit (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins) rst rx rotate-rst rotate-rx product-pins cdf-pins))))
    :in-theory (union-theories '(ts-turn-history-through-commit)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-turn-replaying-the-serial-inputs-through-commit-reaches-the-post-scan-state
 (let* ((frame (ts-row-replay before-frame start)) (to-draw (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
        (history (ts-turn-history-through-commit to-draw rst rx rotate-rst rotate-rx product-pins cdf-pins))
        (selection (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
  (implies (and (<= 262144 (len head-pins)) (<= 2048 (len mass-pins)) (<= 1024 (len cdf-pins)))
    (equal (ts-row-replay history start) (ts-head-arithmetic-slot-state 1024 cdf-pins selection))))
 :hints (("Goal" :use (ts-rng-observed-history-reaches-the-exact-draw)
  :in-theory (union-theories '(ts-turn-history-through-commit ts-cdf-selection-entry ts-cdf-product-entry
     ts-cdf-draw-history-reaches-the-product ts-head-logit-replay-of-appended-history ts-head-logit-slot-state-replays-the-taken-prefix
     (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
