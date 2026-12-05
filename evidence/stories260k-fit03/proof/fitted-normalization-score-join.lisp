; Connect fitted final normalization, all 512 logits and the sampled token to one original residual vector.
(in-package "SV")
(include-book "fitted-reference-vocabulary-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defun ts-join-count (n) (if (zp n) 0 (1+ (ts-join-count (1- n))))))

(local (defthmd ts-join-window-preserves-a-cell
 (implies (and (member-equal pc *ts-sscan-sites*) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-join-count n) :in-theory (union-theories '((:induction ts-join-count)
     ts-ssm-window-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-sscan-each-normalization-clock-preserves-every-activation-ram-word
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))))))

(local (defthmd ts-join-scan-preserves-a-cell
 (implies (and (ts-sscan-aligned-p n pc chunks prior) (member-equal pc *ts-sscan-sites*) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-sscan-finish n chunks prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-sscan-finish n chunks prior)
   :in-theory (union-theories '((:induction ts-sscan-finish) ts-sscan-finish ts-sscan-aligned-p ts-join-window-preserves-a-cell)
                              (theory 'minimal-theory))))))
(local (defthmd ts-join-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-join-root-fields
 (implies (unsigned-byte-p 7 age)
  (let ((s (ts-rc-coordinate pc age ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-rc-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-join-current-age
 (implies (and (natp age) (natp stop) (<= stop 128) (consp pins) (equal (+ age (len pins)) stop))
   (and (unsigned-byte-p 7 age) (natp (1+ age)) (equal (+ (1+ age) (len (cdr pins))) stop)))
 :hints (("Goal" :expand (len pins) :in-theory (enable unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(local (defthmd ts-join-window-length
 (equal (len (append a b)) (+ (len a) (len b)))
 :hints (("Goal" :induct (len a) :in-theory (enable len binary-append)))))
(local (defthmd ts-join-root-layout
 (let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (equal (len digits) 22) (equal (len held) 101))
   (and (equal (len pins) 128) (equal (car (append pins future)) read))))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-window-pins ts-join-window-length binary-append len endp
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e len) (:e binary-+) (:e equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-join-aligned-root-clock-preserves-original-x
 (implies (and (unsigned-byte-p 7 age) (ts-rc-aligned-p 93 age 0 pos pos p prior) (ts-qn-bits-p p) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-join-cursor-fields (env (ts-qn-env p prior)))
                (:instance ts-join-root-fields (pc 93) (ell 0) (limit pos))
                ts-sscan-each-normalization-clock-preserves-every-activation-ram-word)
    :in-theory (union-theories '(ts-rc-aligned-p (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-join-the-root-history-preserves-every-original-x-cell
 (implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-rc-site-p 93 0 pos pos) (ts-clearing-clock-pins-p pins prior)
       (ts-rc-aligned-p 93 age 0 pos pos (car (append pins future)) prior)
       (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-row-replay pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-clearing-clock-pins-p
          ts-qn-bits-p ts-qn-env ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-join-current-age (:instance ts-join-aligned-root-clock-preserves-original-x (p (car pins)))
        (:instance ts-rc-an-uncancelled-clock-advances-the-root-and-program-together (pc 93) (ell 0) (limit pos)
                  (p (car pins)) (q (car (append (cdr pins) future)))))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-join-after-root (clear chunks scale pins prior)
 (ts-row-replay pins (ts-clear-root-entry clear chunks scale prior)))

(defun ts-join-prefix-p (pos clear chunks scale pins prior)
 (let ((root (ts-clear-root-entry clear chunks scale prior)))
   (and (ts-nc-entry-p 90 0 pos pos clear chunks scale prior)
        (equal (len pins) 128) (ts-clearing-clock-pins-p pins root))))

(defthmd ts-join-all-656-final-normalization-clocks-preserve-each-original-input-cell
 (implies (and (ts-join-prefix-p pos clear chunks scale pins prior) (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-join-after-root clear chunks scale pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-nc-one-entry-gives-the-full-ordered-scan-and-reaches-the-root
                             (pc 90) (ell 0) (limit pos) (read (car (append pins nil))))
            (:instance ts-join-window-preserves-a-cell (n 8) (pc 90) (pins clear))
            (:instance ts-join-scan-preserves-a-cell (n 64) (pc 91) (prior (ts-mp-state-at 8 clear prior)))
            (:instance ts-join-window-preserves-a-cell (n 8) (pc 92) (pins scale) (prior (ts-clear-scan-end clear chunks prior)))
            (:instance ts-join-the-root-history-preserves-every-original-x-cell (age 0) (stop 128) (future nil)
                    (prior (ts-clear-root-entry clear chunks scale prior))))
   :in-theory (union-theories '(ts-join-prefix-p ts-join-after-root ts-clear-root-entry ts-clear-scan-end
       (:e binary-+) (:e natp) (:e <) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-join-the-root-result-and-original-model-still-share-all-64-inputs
 (implies (and (ts-join-prefix-p pos clear chunks scale pins prior) (ts-ref-x-ram-agrees-p prior ram tape))
   (ts-ref-x-ram-agrees-p (ts-join-after-root clear chunks scale pins prior) ram tape))
 :hints (("Goal"
  :use ((:instance ts-join-all-656-final-normalization-clocks-preserve-each-original-input-cell
             (probe (ts-ref-x-ram-agrees-p-witness (ts-join-after-root clear chunks scale pins prior) ram tape)))
        (:instance ts-ref-x-ram-agrees-p-necc
             (probe (ts-ref-x-ram-agrees-p-witness (ts-join-after-root clear chunks scale pins prior) ram tape))))
   :expand ((ts-ref-x-ram-agrees-p (ts-join-after-root clear chunks scale pins prior) ram tape))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defun ts-join-window-p (pos clear chunks scale read hold issue digits terminal held store prior)
 (let* ((root (ts-clear-root-entry clear chunks scale prior))
        (pins (ts-rad-window-pins read hold issue digits terminal held store)))
   (and (ts-nc-entry-p 90 0 pos pos clear chunks scale prior)
        (equal (len digits) 22) (equal (len held) 101)
        (ts-clearing-clock-pins-p pins root))))

(local (defthmd ts-join-interval-is-a-complete-prefix
 (implies (ts-join-window-p pos clear chunks scale read hold issue digits terminal held store prior)
  (ts-join-prefix-p pos clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior))
 :hints (("Goal" :use ((:instance ts-join-root-layout (future nil)))
   :in-theory (union-theories '(ts-join-window-p ts-join-prefix-p) (theory 'minimal-theory))))))

(local (defthmd ts-join-23-fits-47
 (implies (unsigned-byte-p 23 x) (unsigned-byte-p 47 x))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthmd ts-join-the-final-square-root-supplies-the-model-divisor-and-first-gain-coordinate
 (let* ((pins (ts-rad-window-pins read hold issue digits terminal held store))
        (after (ts-join-after-root clear chunks scale pins prior)))
  (implies (and (ts-join-window-p pos clear chunks scale read hold issue digits terminal held store prior)
                (ts-ref-x-ram-agrees-p prior ram tape))
   (and (ts-ref-x-ram-agrees-p after ram tape)
        (ts-sscan-defined-p (ts-sscan-vector 64 after))
        (equal (ts-ret-den-value after) (ts-ref-divisor after))
        (equal (ts-ret-den-value after) (ts-ref-divisor prior))
        (posp (ts-ret-den-value after)) (unsigned-byte-p 47 (ts-ret-den-value after))
        (equal (ts-body-state (ts-qn-env next after)) (ts-frame-stop-state 0 0 pos)))))
 :hints (("Goal" :use
   (ts-join-interval-is-a-complete-prefix
    (:instance ts-nc-one-entry-gives-the-full-ordered-scan-and-reaches-the-root (pc 90) (ell 0) (limit pos))
    (:instance ts-rc-a-single-program-entry-establishes-all-square-root-controls
           (pc 93) (ell 0) (limit pos) (prior (ts-clear-root-entry clear chunks scale prior)))
    (:instance ts-nc-a-single-normalizer-entry-computes-the-positive-denominator-of-the-original-activation-vector
           (pc 90) (ell 0) (limit pos) (next nil))
    (:instance ts-join-the-root-result-and-original-model-still-share-all-64-inputs
            (pins (ts-rad-window-pins read hold issue digits terminal held store)))
    ts-ref-the-fitted-input-vector-is-the-trained-programs-activation-list
    (:instance ts-ref-the-fitted-input-vector-is-the-trained-programs-activation-list
        (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-join-23-fits-47
        (x (ts-ret-den-value (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))))
  :in-theory (union-theories '(ts-join-window-p ts-join-after-root ts-ret-den-value ts-ref-divisor
      ts-rc-aligned-p ts-rc-coordinate ts-frame-stop-state ts-frame-coordinate
      (:e member-equal) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-join-the-656-clock-prefix-supplies-all-numerical-gain-loop-hypotheses
 (let* ((pins (ts-rad-window-pins read hold issue digits terminal held store))
        (after (ts-join-after-root clear chunks scale pins prior))
        (next (ts-ret-next-pin records future)))
  (implies (and (ts-join-window-p pos clear chunks scale read hold issue digits terminal held store prior)
            (ts-ref-x-ram-agrees-p prior ram tape) (ts-ret-trace-p 64 records after)
            (ts-iter-agrees-p nil (ts-qn-env next after)))
    (and (ts-ret-eligible 64 records pos future after) (ts-ref-x-ram-agrees-p after ram tape)
         (equal (ts-ret-den-value after) (ts-ref-divisor after)))))
 :hints (("Goal" :use ((:instance ts-join-the-final-square-root-supplies-the-model-divisor-and-first-gain-coordinate
                               (next (ts-ret-next-pin records future))))
   :in-theory (union-theories '(ts-ret-eligible ts-ret-aligned ts-nw-aligned-p (:e zp) (:e binary-+) (:e unary--) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-join-live-window-starts-uncancelled
 (implies (and (consp pins) (ts-clearing-clock-pins-p pins prior))
    (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env (caar pins) (cadar pins) prior)) 0))
 :hints (("Goal" :expand ((ts-clearing-clock-pins-p pins prior))
    :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not-induct t))))

(defun ts-join-score-clocks-p (clears pins frame)
 (and (equal (len clears) 4096) (ts-clearing-clock-pins-p clears frame)
      (equal (len pins) 262144) (ts-clearing-clock-pins-p pins (ts-row-replay clears frame))))

(local (defthmd ts-join-nonzero-length-implies-cons
 (implies (not (equal (len xs) 0)) (consp xs))
 :hints (("Goal" :expand ((len xs)) :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local (defthmd ts-join-head-windows-are-nonempty
 (implies (ts-join-score-clocks-p clears pins frame) (and (consp clears) (consp pins)))
 :hints (("Goal" :use ((:instance ts-join-nonzero-length-implies-cons (xs clears))
                       (:instance ts-join-nonzero-length-implies-cons (xs pins)))
  :in-theory (union-theories '(ts-join-score-clocks-p (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd ts-join-vocabulary-live-clocks
 (let* ((start (ts-row-replay clears frame)) (first (ts-head-arithmetic-slot-env 0 pins start)))
  (implies (and (ts-join-score-clocks-p clears pins frame)
                (equal (ts-body-state (ts-qn-env (car clears) frame)) (ts-clearing-entry pos)))
      (and (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
           (ts-head-entry-live-clear-window-p clears frame 0)
           (equal (svex-eval (ts-control-cancel-form) first) 0)
           (ts-head-clock-uncanceled-window-p pins start 0))))
 :hints (("Goal" :use (ts-join-head-windows-are-nonempty
        (:instance ts-join-live-window-starts-uncancelled (pins clears) (prior frame))
        (:instance ts-join-live-window-starts-uncancelled (prior (ts-row-replay clears frame)))
        (:instance ts-clearing-the-entry-state-sets-the-logit-clear-condition (limit pos)
                               (env (ts-row-edge-env (caar clears) (cadar clears) frame)))
        (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history clears) (prior frame) (pos 0))
        (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history pins) (prior (ts-row-replay clears frame)) (pos 0)))
    :in-theory (union-theories '(ts-join-score-clocks-p ts-qn-env ts-join-live-window-starts-uncancelled
            ts-cdf-clock-initial-slot nth len (:e len) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp)
            (:e binary-+) (:e zp) (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-join-source-to-head-p (pos clear chunks scale read hold issue digits terminal held store prior ram tape records clears pins)
 (let* ((root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (after (ts-join-after-root clear chunks scale root-pins prior))
        (frame (ts-ret-after 64 records after)))
  (and (unsigned-byte-p 7 pos) (ts-join-window-p pos clear chunks scale read hold issue digits terminal held store prior)
       (ts-ref-x-ram-agrees-p prior ram tape) (ts-ret-trace-p 64 records after)
       (ts-iter-agrees-p nil (ts-qn-env (ts-ret-next-pin records (car clears)) after))
       (ts-join-score-clocks-p clears pins frame))))

(defthmd ts-join-the-original-residual-supplies-the-reference-frame-and-the-fitted-head-schedule
 (let* ((root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (after (ts-join-after-root clear chunks scale root-pins prior))
        (frame (ts-ret-after 64 records after)) (normalized (ts-head-logit-reference-normalization pos ram tape)))
  (implies (ts-join-source-to-head-p pos clear chunks scale read hold issue digits terminal held store prior ram tape records clears pins)
    (and (ts-head-logit-frame-realizes-reference-normalization-p frame normalized tape)
         (ts-head-maximum-qualified-scan-p clears pins frame))))
 :hints (("Goal" :use
   ((:instance ts-join-the-656-clock-prefix-supplies-all-numerical-gain-loop-hypotheses (future (car clears)))
    (:instance ts-ref-a-reached-final-normalization-frame-realizes-the-original-trained-model (future (car clears))
        (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-ret-all-sixty-four-trained-normalization-results-reach-the-vocabulary-frame
       (probe 0) (future (car clears))
       (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined
       (normalized (ts-head-logit-reference-normalization pos ram tape))
       (frame (ts-ret-after 64 records (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior))))
    (:instance ts-join-vocabulary-live-clocks
       (frame (ts-ret-after 64 records (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))))
    :in-theory (union-theories '(ts-join-source-to-head-p ts-head-maximum-qualified-scan-p ts-clearing-entry ts-join-score-clocks-p
          (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-join-the-fitted-score-write-is-the-trained-model-logit-from-the-residual
 (let* ((frame (ts-ret-after 64 records (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
        (head-start (ts-row-replay clears frame))
        (write-env (ts-head-arithmetic-slot-env (+ (* 512 row) 511) head-pins head-start))
        (score (ts-head-logit-reference-row-score row pos ram tape)) (word (loghead 40 score)))
    (implies (and (ts-join-source-to-head-p pos clear chunks scale read hold issue digits terminal held store prior ram tape records clears head-pins) (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
       (and (equal (svex-eval (ts-sampler-store-score-form) write-env) 1)
            (equal (svex-eval (ts-head-score-word-form "head_score" 40) write-env) word)
            (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) write-env)) score)
            (equal (svex-eval (ts-row-port-enable-form plane t) write-env) 1)
            (equal (svex-eval (ts-row-port-base-form plane t) write-env) (* 32 row))
            (equal (svex-eval (ts-sampler-write-data-form plane) write-env)
                   (if (equal plane 0) (4vec-part-select 0 32 word) (4vec-part-select 32 8 word))))))
 :hints (("Goal" :use ((:instance ts-join-the-original-residual-supplies-the-reference-frame-and-the-fitted-head-schedule (pins head-pins))
             (:instance ts-head-logit-cleared-head-scan-writes-each-reference-score (pins head-pins) (frame (ts-ret-after 64 records (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))))
    :in-theory (union-theories '(ts-head-maximum-qualified-scan-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund ts-join-sampling-clocks-p (clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins)
  (let* ((head-start (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins head-start))
         (mass-start (ts-head-arithmetic-slot-state 262144 head-pins head-start))
         (draw (ts-row-edge-env rst rx (ts-cdf-draw-entry clears head-pins frame mass-pins)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after (ts-cdf-draw-entry clears head-pins frame
           mass-pins) (list rst rx)))))
    (and (equal (svex-eval (ts-control-phase-form) first) 0)
         (<= 2048 (len mass-pins)) (ts-head-clock-uncanceled-window-p mass-pins mass-start 0)
         (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
         (equal (svex-eval (ts-control-cancel-form) draw) 0)
         (equal (svex-eval (ts-control-cancel-form) rotate) 0)
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) draw))
         (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) draw))
         (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins
           (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx) 0)
         (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins
           (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins) 0))))

(defthmd ts-join-a-completed-temperature-one-step-writes-the-sampled-token-from-the-original-residual
 (let* ((frame (ts-ret-after 64 records (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos ram tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
  (implies (and (ts-join-source-to-head-p pos clear chunks scale read hold issue digits terminal held store prior ram tape records clears head-pins)
          (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
     (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
          (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
          (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-join-the-original-residual-supplies-the-reference-frame-and-the-fitted-head-schedule (pins head-pins))
              (:instance ts-cdf-last-cross-commits-the-executable-sampled-token-to-tape (frame (ts-ret-after 64 records (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))))
    :in-theory (union-theories '(ts-join-sampling-clocks-p ts-cdf-complete-scan-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
