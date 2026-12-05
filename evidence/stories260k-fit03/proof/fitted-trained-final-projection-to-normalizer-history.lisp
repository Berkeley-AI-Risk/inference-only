; Derive the final normalizer inputs from the trained gates and the last 98,304 projection and residual clocks.
(in-package "SV")
(include-book "fitted-trained-final-root-to-gain-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-tailout-pc-field(let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-tailout-contacts
 (let ((s (ts-body-state env)))
  (implies (and (ts-outwalk-clock-p s) (ts-div-safe-flags-p env) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
      (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-body-canonical-active-p s) (< (nth 2 s) 99) (ts-div-source-ready-p env)
       (< (svex-eval (ts-launch-observe :pc) env) 99) (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env))))
 :hints (("Goal" :use (ts-tailout-pc-field ts-engine-op-is-the-program-opcode ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil))
     ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks ts-engine-ready-arithmetic-discharges-the-running-clock-condition)
   :in-theory (union-theories '(ts-outwalk-clock-p ts-midexp-cursor ts-engine-op ts-iter-extra-contacts-p
      ts-div-source-ready-p ts-div-safe-flags-p ts-div-flag ts-engine-core-bit (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailout-a-projection-or-residual-clock-preserves-the-engines-and-faults-needed-for-final-normalization
 (implies (and (ts-outwalk-clock-p s)
      (ts-tailroot-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (ts-tailroot-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p)))
 :hints (("Goal" :use ((:instance ts-tailout-contacts (env (ts-qn-env p prior)))
       (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
    :in-theory (union-theories '(ts-tailroot-state-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-tailout-coordinate (i pos)
 (if (< i 97280) (ts-outwalk-coordinate 86 i 4 pos pos) (ts-resrow-coordinate 88 (- i 97280) 4 pos pos)))
(local (defthmd ts-tailout-domains
 (implies (unsigned-byte-p 7 pos) (and (ts-ds-domain 86 0 4 pos pos) (ts-resrow-domain 88 4 pos pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-domain ts-resrow-domain ts-pc-site-p (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal))
    (theory 'minimal-theory))))))
(local (defthmd ts-tailout-boundaries
 (and (equal (ts-outwalk-coordinate 86 97280 4 pos pos) (ts-resrow-coordinate 88 0 4 pos pos))
      (equal (ts-tailout-coordinate 98304 pos) (ts-midrms-coordinate 90 0 0 pos pos))
      (equal (ts-tailout-coordinate 0 pos) (ts-mc-coordinate 84 0 0 0 4 pos pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-outwalk-coordinate ts-resrow-coordinate ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
       ts-tailout-coordinate ts-mc-coordinate (:e ts-outwalk-site) (:e ts-outwalk-age) (:e ts-outwalk-row) (:e ts-outwalk-column)
       (:e ts-resrow-pc) (:e member-equal) (:e loghead) (:e logtail) (:e binary-+) (:e unary--) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailout-arithmetic
 (implies (and (natp i) (< i 98304))
  (and (implies (and (< i 97280) (not (< (1+ i) 97280))) (equal (1+ i) 97280))
       (implies (<= 97280 i) (and (unsigned-byte-p 10 (- i 97280))
               (not (< (1+ i) 97280)) (equal (- (1+ i) 97280) (1+ (- i 97280)))))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-tailout-ordinary-clock
 (implies (ts-resreg-ordinary-p s) (ts-outwalk-clock-p s))
 :hints (("Goal" :in-theory (union-theories '(ts-resreg-ordinary-p ts-outwalk-clock-p) (theory 'minimal-theory))))))
(defthmd ts-tailout-the-last-98304-projection-and-residual-clocks-follow-one-controller-schedule
 (let ((s (ts-tailout-coordinate i pos)))
  (implies (and (natp i) (< i 98304) (unsigned-byte-p 7 pos))
   (and (ts-outwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-tailout-coordinate (1+ i) pos)))))
 :hints (("Goal" :cases ((< i 97280) (< (1+ i) 97280)) :use (ts-tailout-domains ts-tailout-arithmetic ts-tailout-boundaries
    (:instance ts-outwalk-every-output-projection-clock-has-the-next-reference-instruction-coordinate (pc 86) (ell 4) (limit pos))
    (:instance ts-resrow-the-ordinary-clock-at-every-residual-age-has-the-next-trained-controller-coordinate (pc 88) (i (- i 97280)) (ell 4) (limit pos)))
   :in-theory (union-theories '(ts-tailout-coordinate ts-tailout-ordinary-clock (:e ts-outwalk-end) (:e binary-+) (:e unary--) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-tailout-count (n) (if (zp n) 0 (1+ (ts-tailout-count (1- n))))))
(local (defthmd ts-tailout-previous
 (implies (and (posp n) (<= n 98304)) (and (natp (1- n)) (<= (1- n) 98304) (natp (1- n))
    (< (1- n) 98304) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(defthmd ts-tailout-one-entry-controls-the-engines-through-the-last-projection-and-residual
 (implies (and (natp n) (<= n 98304) (unsigned-byte-p 7 pos)
     (ts-tailroot-state-p (ts-tailout-coordinate 0 pos) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-tailout-coordinate n pos) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-tailout-count n) :in-theory (union-theories '((:induction ts-tailout-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-tailout-previous
       (:instance ts-tailout-the-last-98304-projection-and-residual-clocks-follow-one-controller-schedule (i (1- n)))
       (:instance ts-tailout-a-projection-or-residual-clock-preserves-the-engines-and-faults-needed-for-final-normalization
         (s (ts-tailout-coordinate (1- n) pos)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-mp-env-at natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-tailout-the-last-98304-clocks-deliver-the-final-normalization-controller-and-both-engines
 (let ((after (ts-mp-state-at 98304 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 98304 pins prior)
      (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 0 pins) prior)) (ts-fp-safe-p prior))
    (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 98304 pins) after)))
 :hints (("Goal" :use (ts-tailout-boundaries (:instance ts-tailout-one-entry-controls-the-engines-through-the-last-projection-and-residual (n 98304))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth 0 pins))))
   :in-theory (union-theories '(ts-tailroot-state-p ts-mc-aligned-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailout-first-pin
 (equal (ts-ms-pin (ts-midhist-scan-rows 64 0 pins) q) (nth 0 pins))
 :hints (("Goal" :expand ((ts-midhist-scan-rows 64 0 pins) (ts-fb-ticks 8 0 pins))
    :in-theory (union-theories '(ts-ms-pin nth car-cons cdr-cons (:e car) (:e cdr) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-tailout-the-trained-gate-vector-and-residual-supply-the-final-normalizer-on-the-original-clock
 (let* ((before (ts-fj-layer-state 39 4 pos ram tape)) (after (ts-mp-state-at 98304 pins prior))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 98304 pins prior)
        (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 0 pins) prior)) (ts-fp-safe-p prior)
        (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 86 prior before tape))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 98304 pins) after))))
 :hints (("Goal" :use (ts-tailout-the-last-98304-clocks-deliver-the-final-normalization-controller-and-both-engines
     (:instance ts-outtail-the-final-projection-and-residual-records-all-come-from-the-98304-original-pin-samples
       (ell 4) (ram (ts-fj-layer-state 39 4 pos ram tape)))
     (:instance ts-pe-last-layer-projection-establishes-the-model-inputs-to-the-final-residual
       (zeros (ts-midhist-scan-rows 64 0 pins)) (rows (ts-outdat-rows 64 512 86 pins)) (scales (ts-outdat-scale-rows 64 88576 pins)) (next (ts-pc-next-pin (ts-resrow-records 64 97280 pins) (nth 98304 pins))))
     (:instance ts-pc-the-last-fitted-residual-establishes-the-original-layer-output-at-head-entry
       (records (ts-resrow-records 64 97280 pins)) (prior (ts-pr-after 64 (ts-outdat-scale-rows 64 88576 pins)
       (ts-wv-after 64 0 86 4 (ts-fj-layer-state 39 4 pos ram tape) tape (ts-outdat-rows 64 512 86 pins) (ts-sscan-finish 64 (ts-midhist-scan-rows 64 0 pins) prior)))) (q (nth 98304 pins))))
   :in-theory (union-theories '(ts-tailout-first-pin ts-fj-layer-state) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-tailout-in-the-original-history
 (let* ((gate (ts-mp-state-at 312080 raw start)) (after (ts-mp-state-at 410384 raw start)) (before (ts-fj-layer-state 39 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 690146 raw start)
      (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 312080 raw) gate)) (ts-fp-safe-p gate)
      (ts-ref-x-ram-agrees-p gate before tape) (ts-src-input-vector-agrees-p 86 gate before tape))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 410384 raw) after))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 410384) (pins raw) (prior start))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 312080) (n 98304) (pins raw) (prior start))
     (:instance ts-tailout-the-trained-gate-vector-and-residual-supply-the-final-normalizer-on-the-original-clock
       (pins (nthcdr 312080 raw)) (prior (ts-mp-state-at 312080 raw start))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
       (:e nfix) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailout-the-690146-clock-token-theorem-follows-from-the-post-activation-entry-and-its-trained-vectors
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (gate (ts-mp-state-at 312080 raw start)) (gated (ts-fj-layer-state 39 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 312080 raw) gate)) (ts-fp-safe-p gate)
     (ts-ref-x-ram-agrees-p gate gated tape) (ts-src-input-vector-agrees-p 86 gate gated tape)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-tailroot-the-690146-clock-token-theorem-uses-the-trained-activation-and-engines-at-final-normalization-entry
     (:instance ts-tailout-in-the-original-history (start (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
