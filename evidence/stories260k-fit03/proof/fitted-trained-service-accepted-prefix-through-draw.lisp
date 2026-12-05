; Reduce request and UART proofs to the live clocks that have already elapsed.
(in-package "SV")
(include-book "fitted-trained-service-startup-and-cancel-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-indexed-schedule-prefixes-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins))
          (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins)
           :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
 (implies (natp n)
   (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior)
          (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::fix fix-of-number acl2::unicity-of-0 (:e zp) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-reached-scoring-boundary-has-the-pre-scoring-control-history
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (history (ts-fb-ticks score 0 pins)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p score pins start))
   (and (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-exp-contacts-p history start))))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
         (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
      ts-lpos-the-accepted-step-derives-arithmetic-handshakes-from-the-issued-operands
      ts-lpos-the-accepted-step-derives-all-pre-scoring-control-from-the-engine-contacts)
   :in-theory (union-theories '(ts-lpos-request-commit-clock ts-lpos-request-before-scoring-clock natp posp
      (:type-prescription ts-lpos-request-projection-clock) acl2::associativity-of-+
      acl2::commutativity-of-+ acl2::fold-consts-in-+ (:e integerp) (:e equal) (:e binary-+) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))

(local (defthmd ts-lpos-prefix-clock-natural
 (implies (and (natp pos) (natp n))
   (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (e/d (ts-lpos-prefix-clock ts-lpos-one-position-clock-is-linear-in-causal-length natp zp)
       (ts-lpos-end-clock))))))

(local (defthmd ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
 (equal (ts-lpos-request-before-scoring-clock cached limit)
        (+ (ts-kfinal-request-last-layer-clock cached limit) 14480))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-last-layer-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock
       ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-a-position-clock-is-natural-for-every-causal-position
 (implies (unsigned-byte-p 7 limit)
   (natp (ts-lpos-end-clock limit)))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-kfinal-a-terminal-position-supplies-the-complete-cache-and-normalizer
 (let* ((out (ts-mp-state-at (ts-lpos-end-clock limit) pins prior))
        (after (ts-lpos-model-output limit ram tape)))
  (implies (and (unsigned-byte-p 7 limit) (ts-lpos-tape-p limit limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lpos-end-clock limit) pins prior))
    (and (ts-kframe-cache-prefix-agrees-p (1+ limit) 0 out after tape)
         (ts-ref-x-ram-agrees-p out after tape)
         (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 limit limit) (nth (ts-lpos-end-clock limit) pins) out))))
 :hints (("Goal" :use (
    (:instance ts-lpos-the-complete-position-delivers-the-executable-activation-and-advances-the-cache (pos limit))
    (:instance ts-lpos-five-completed-layers-supply-the-cache-prefix-of-the-next-position
          (pos limit) (prior (ts-mp-state-at (ts-lpos-end-clock limit) pins prior)) (ram (ts-lpos-model-output limit ram tape))))
  :in-theory (union-theories '(ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate member-equal endp car-cons cdr-cons
       unsigned-byte-p integer-range-p natp (:e expt) (:e endp) (:e consp) (:e <) (:e natp) (:e equal))
        (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-a-terminal-position-leaves-the-executable-full-tape-cache
 (implies (and (unsigned-byte-p 7 limit) (equal (1+ limit) (len tape)))
  (equal (ts-lpos-model-output limit (ts-lpos-model-prefix limit 0 nil tape) tape)
         (ts-lpos-model-prefix (len tape) 0 nil tape)))
 :hints (("Goal" :use ((:instance ts-lpos-executable-prefixes-compose (a limit) (b 1) (pos 0) (ram nil)))
   :expand ((:free (p ram) (ts-lpos-model-prefix 1 p ram tape))
            (:free (p ram) (ts-lpos-model-prefix 0 p ram tape)))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p natp acl2::commutativity-of-+
       acl2::unicity-of-0 fix-of-number (:e <) (:e expt) (:e zp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
 (let ((k (ts-lpos-prefix-clock cached (- limit cached))))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
     (and (natp k) (natp (+ k 520)) (<= 520 (ts-lpos-end-clock limit)))))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-natural (pos cached) (n (- limit cached))))
   :in-theory (union-theories '(ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-service-the-entry-identifies-the-last-tape-position
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (equal (ts-lpos-request-limit regs) (1- (len tape))))
  :hints (("Goal" :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
       acl2::loghead-identity unsigned-byte-p integer-range-p posp natp
       (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-service-the-scoring-cut-follows-the-full-last-tape-position
 (let* ((k (ts-lpos-request-terminal-clock cached limit))
        (end (ts-kfinal-request-last-layer-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp k) (natp end) (natp (+ k 520)) (<= (+ k 520) score) (<= end score)
        (equal score (+ k (ts-lpos-end-clock limit) 14480)))))
 :hints (("Goal" :use (ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
                       ts-issue-the-final-normalizer-clock-has-a-natural-tape-prefix
                       ts-kfinal-a-position-clock-is-natural-for-every-causal-position)
   :in-theory (union-theories '(ts-lpos-request-terminal-clock ts-kfinal-request-last-layer-clock
       natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       acl2::associativity-of-+ acl2::fold-consts-in-+ (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-a-cached-prefix-plus-its-remainder-is-the-full-length
 (implies (and (integerp a) (integerp b))
   (equal (+ a (- a) b) b))
 :hints (("Goal" :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-the-trained-terminal-tape-prefix-is-the-zero-origin-model
 (implies (and (natp cached) (natp limit) (<= cached limit))
   (equal (ts-lpos-model-prefix (- limit cached) cached
                                 (ts-lpos-model-prefix cached 0 nil tape) tape)
          (ts-lpos-model-prefix limit 0 nil tape)))
 :hints (("Goal"  :use ((:instance ts-lpos-executable-prefixes-compose (a cached)
                             (b (- limit cached)) (pos 0) (ram nil))
               (:instance ts-service-a-cached-prefix-plus-its-remainder-is-the-full-length (a cached) (b limit)))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::inverse-of-+
       acl2::unicity-of-0 acl2::associativity-of-+ acl2::commutativity-2-of-+ fix-of-number (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-service-the-scoring-prefix-completes-its-last-computed-cache-page
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-kfinal-request-last-layer-clock cached limit))
        (out (ts-mp-state-at end pins start))
        (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-nc-live-window-p (ts-lpos-request-before-scoring-clock cached limit) pins start))
   (and (natp end) (unsigned-byte-p 7 limit) (equal (1+ limit) (len tape))
        (ts-kframe-cache-prefix-agrees-p (len tape) 0 out ram tape)
        (ts-ref-x-ram-agrees-p out ram tape)
        (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 limit limit) (nth end pins) out))))
 :hints (("Goal" :use (
    ts-issue-the-request-entry-has-legal-start-and-limit
    ts-service-the-entry-identifies-the-last-tape-position
    ts-service-the-reached-scoring-boundary-has-the-pre-scoring-control-history
    (:instance ts-service-the-scoring-cut-follows-the-full-last-tape-position
      (limit (ts-lpos-request-limit regs)))
    (:instance ts-issue-an-accepted-request-reaches-the-tape-entry-at-each-completed-position-prefix
      (pos (ts-lpos-request-limit regs))
      (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-service-the-trained-terminal-tape-prefix-is-the-zero-origin-model
      (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-a-position-clock-is-natural-for-every-causal-position (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-a-terminal-position-leaves-the-executable-full-tape-cache (limit (ts-lpos-request-limit regs)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (i (+ 520 (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs))))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (i (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
         (n (ts-lpos-end-clock (ts-lpos-request-limit regs)))
         (k (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-kfinal-a-terminal-position-supplies-the-complete-cache-and-normalizer
         (limit (ts-lpos-request-limit regs))
         (ram (ts-lpos-model-prefix (ts-lpos-request-limit regs) 0 nil tape))
         (pins (nthcdr (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)) pins))
         (prior (ts-mp-state-at (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs))
                               pins (ts-lpos-launched-state rst rx prior)))))
  :in-theory (union-theories '(ts-lpos-request-terminal-clock ts-kfinal-request-last-layer-clock ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       acl2::nth-of-nthcdr natp unsigned-byte-p integer-range-p (:e expt) acl2::nfix-when-natp acl2::commutativity-of-+ acl2::associativity-of-+
       acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number
       (:compound-recognizer acl2::natp-compound-recognizer) (:type-prescription len) (:e natp) (:e equal) (:e binary-+))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-scoring-prefix-attaches-the-trained-normalizer-frame
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (clear (ts-kfinal-request-clearing-clock cached limit))
        (frame (ts-mp-state-at clear pins start)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-nc-live-window-p (ts-lpos-request-before-scoring-clock cached limit) pins start))
   (and (ts-head-entry-clear-at-position-p (ts-mp-env-at clear pins start) 0)
        (ts-head-logit-frame-realizes-reference-normalization-p
          frame (ts-head-logit-reference-normalization limit ram tape) tape))))
 :hints (("Goal" :use (
    ts-service-the-scoring-prefix-completes-its-last-computed-cache-page
    ts-issue-the-request-entry-has-legal-start-and-limit
    (:instance ts-service-the-scoring-cut-follows-the-full-last-tape-position
       (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
       (limit (ts-lpos-request-limit regs)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
       (i (+ 10384 (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs))))
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs))) (n 10384)
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-tailframe-the-trained-final-normalizer-supplies-the-physical-vocabulary-frame-and-clear-entry
       (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
       (pins (nthcdr (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-mp-state-at (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs))
                             pins (ts-lpos-launched-state rst rx prior)))
       (q (nth (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins)))
    (:instance ts-clearing-the-entry-state-sets-the-logit-clear-condition
       (limit (ts-lpos-request-limit regs))
       (env (ts-mp-env-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))
                         pins (ts-lpos-launched-state rst rx prior)))))
  :in-theory (union-theories '(ts-kfinal-request-clearing-clock ts-mp-env-at
        ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
        acl2::nfix-when-natp acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
        fix-of-number acl2::unicity-of-0 (:compound-recognizer acl2::natp-compound-recognizer)
        (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-service-the-sampler-is-idle-on-the-reached-vocabulary-entry
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (ts-nc-live-window-p score pins start))
    (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at score pins start)) 0)))
 :hints (("Goal" :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      ts-service-the-reached-scoring-boundary-has-the-pre-scoring-control-history
      (:instance ts-lpos-the-request-clock-is-positive (limit (ts-lpos-request-limit regs)))
      (:instance ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
         (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
         (q (nth (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins)))
      (:instance ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
         (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior))))
    :in-theory (union-theories '(ts-lpos-request-precursor-p ts-lpos-request-entry-p ts-lpos-request-limit
        ts-lpos-launched-state ts-mp-env-at posp natp (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-live-vocabulary-prefix-types-the-next-arbitrary-pin-edge
 (let* ((n (+ 1 k))
        (first (ts-head-arithmetic-slot-env 0 pins prior))
        (env (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state n pins prior))))
  (implies (and (natp k) (< k 262144) (< k (len pins))
                (ts-head-clock-live-mac-p first) (equal (ts-head-clock-position first) 0)
                (equal (svex-eval (ts-control-phase-form) first) 0)
                (ts-head-clock-uncanceled-window-p pins prior 0))
    (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                     (svex-eval (ts-control-phase-form) env)))
         (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                           (svex-eval (ts-settings-commit-row-field) env)))
         (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
     (:instance ts-head-maximum-indexed-head-clock-is-live (n k))
     (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge (n k))
     (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n k))
     (:instance ts-head-clock-state-after-uses-the-two-pin-bits
       (pins (nth k pins)) (prior (ts-head-arithmetic-slot-state k pins prior)))
     (:instance ts-service-a-live-vocabulary-clock-hands-off-typed-active-controls-even-if-the-next-edge-cancels
       (rst (car (nth k pins))) (rx (cadr (nth k pins)))
       (prior (ts-head-arithmetic-slot-state k pins prior))))
    :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-service-core-idle-p ts-service-core-completion-p
        natp fix-of-number acl2::commutativity-of-+ (:e equal) (:e <))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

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
 (implies (and (natp k) (natp n) (<= (+ k n) 268288) (<= n 262144) (ts-nc-live-window-p 268288 pins prior))
   (and (equal (len (ts-fb-ticks n k pins)) n)
      (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))
      (ts-head-clock-uncanceled-window-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior) 0)
      (equal (ts-row-replay (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))
      (equal (ts-head-arithmetic-slot-state n (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior))))
 :hints (("Goal" :use (ts-last-live-interval (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 268288) (i (+ k n)))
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
  (implies (and (ts-nc-live-window-p 268288 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
     (ts-head-logit-frame-realizes-reference-normalization-p prior normalized tape))
   (ts-head-maximum-qualified-scan-p clears head prior)))
 :hints (("Goal" :use ((:instance ts-tailbus-clock-span (k 0) (n 4096)) (:instance ts-tailbus-clock-span (k 4096) (n 262144))
   (:instance ts-clearing-uncancelled-pins-supply-both-vocabulary-windows (history (ts-fb-ticks 4096 0 pins)) (pos 0))
   (:instance ts-head-logit-frame-realizing-reference-normalization-is-defined (frame prior))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 268288) (i 4097)) (:instance ts-tailbus-one-pin (i 4096))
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
(defthmd ts-service-the-vocabulary-and-mass-prefix-supplies-serial-controls-up-to-the-draw
 (let ((start (ts-mp-state-at 4096 pins prior)))
  (implies (and (ts-nc-live-window-p 268288 pins prior) (ts-head-entry-clear-at-position-p (ts-mp-env-at 0 pins prior) 0)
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


(local (defthmd ts-service-the-accepted-clock-cuts-for-scoring-and-draw
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (and (equal score (+ 4096 clear)) (equal draw (+ 268288 clear))
       (equal draw (+ 264192 score)) (equal commit (+ 1090 draw))))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
      ts-lpos-request-before-scoring-clock ts-lpos-request-draw-clock ts-lpos-request-commit-clock
      ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-service-the-accepted-clock-cuts-are-natural
 (let* ((clear (ts-kfinal-request-clearing-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (draw (ts-lpos-request-draw-clock cached limit)))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
   (and (natp clear) (natp score) (natp draw))))
 :hints (("Goal" :use (ts-service-the-accepted-clock-cuts-for-scoring-and-draw
                         ts-service-the-scoring-cut-follows-the-full-last-tape-position)
   :in-theory (union-theories '(ts-kfinal-request-clearing-clock natp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-service-a-reached-vocabulary-frame-supplies-serial-controls-through-the-mass-scan
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
         (ts-nc-live-window-p (ts-lpos-request-draw-clock cached limit) pins start))
   (ts-link-core-history-p (ts-fb-ticks 264192 score pins) (ts-mp-state-at score pins start))))
 :hints (("Goal" :use (ts-issue-the-request-entry-has-legal-start-and-limit
     (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
     (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))
        (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
        (n 268288) (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)))
        (prior (ts-lpos-launched-state rst rx prior)))
     ts-service-the-sampler-is-idle-on-the-reached-vocabulary-entry
     ts-service-the-scoring-prefix-attaches-the-trained-normalizer-frame
     (:instance ts-service-the-vocabulary-and-mass-prefix-supplies-serial-controls-up-to-the-draw
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))
                             pins (ts-lpos-launched-state rst rx prior)))
       (normalized (ts-head-logit-reference-normalization (ts-lpos-request-limit regs)
                        (ts-lpos-model-prefix (len tape) 0 nil tape) tape))))
   :in-theory (union-theories '(
       ts-tailframe-shift-ticks ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number natp
       (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-service-a-live-accepted-prefix-supplies-serial-controls-up-to-draw
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (draw (ts-lpos-request-draw-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
         (ts-nc-live-window-p (ts-lpos-request-draw-clock cached limit) pins start))
   (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks draw 0 pins)) prior)))
 :hints (("Goal" :use (
    ts-issue-the-request-entry-has-legal-start-and-limit
    (:instance ts-service-the-accepted-clock-cuts-are-natural (limit (ts-lpos-request-limit regs)))
    (:instance ts-service-the-accepted-clock-cuts-for-scoring-and-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)))
       (i (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
       (prior (ts-lpos-launched-state rst rx prior)))
    ts-service-a-reached-vocabulary-frame-supplies-serial-controls-through-the-mass-scan
    (:instance ts-issue-an-accepted-uncancelled-pre-scoring-prefix-supplies-the-serial-controls
       (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-tailframe-join (a (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (b 264192) (k 0))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (k 0)
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
       (a (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
       (b (ts-fb-ticks 264192 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))))
  :expand ((ts-mp-state-at 0 pins (ts-lpos-launched-state rst rx prior))
      (append (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
              (ts-fb-ticks 264192 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins)))
   :in-theory (union-theories '(ts-lpos-request-precursor-p ts-lpos-request-entry-p ts-lpos-request-limit
       ts-lpos-launched-state
       ts-row-replay binary-append ts-tailframe-zero acl2::unicity-of-0 car-cons cdr-cons endp (:e endp) (:e consp) (:e car) (:e cdr)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number (:e natp) (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

