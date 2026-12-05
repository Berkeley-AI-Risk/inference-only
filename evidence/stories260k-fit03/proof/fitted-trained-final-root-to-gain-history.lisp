; Propagate the final square-sum and root state to the gain loop, including its numerical divisor.
(in-package "SV")
(include-book "fitted-trained-final-gain-engine-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-tailroot-layout (i pos)
 (let* ((at (ts-midrms-pc 90 i)) (age (ts-midrms-age i)) (row (ts-midrms-row i)) (s (ts-midrms-coordinate 90 i 0 pos pos))
        (next (ts-midrms-coordinate 90 (1+ i) 0 pos pos)))
   (and (member-equal at '(90 91 92 93)) (unsigned-byte-p 8 at) (< at 99) (unsigned-byte-p 7 age)
        (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) at) (equal (nth 3 s) age) (equal (nth 8 s) pos)
        (if (< i 528)
         (and (ts-nc-site-p at row 0 pos pos) (unsigned-byte-p 3 age)
              (equal s (ts-nc-coordinate at age row 0 pos pos))
              (equal next (ts-nc-coordinate at (1+ age) row 0 pos pos)))
         (and (ts-rc-site-p at 0 pos pos) (equal s (ts-rc-coordinate at age 0 pos pos))
              (equal next (ts-rc-coordinate at (1+ age) 0 pos pos)))))))

(local (fgl::def-fgl-thm ts-tailroot-checked-layout
 (let ((i (loghead 10 i)) (pos (loghead 7 pos))) (implies (< i 656) (ts-tailroot-layout i pos))) :rule-classes nil))
(local (fgl::def-fgl-thm ts-tailroot-four-decodes
 (let ((pos (loghead 7 pos))) (and (ts-midrms-no-issue 90 pos) (ts-midrms-no-issue 91 pos)
    (ts-midrms-no-issue 92 pos) (ts-midrms-no-issue 93 pos))) :rule-classes nil))
(local (defthmd ts-tailroot-decode
 (implies (and (member-equal at '(90 91 92 93)) (unsigned-byte-p 7 pos)) (ts-midrms-no-issue at pos))
 :hints (("Goal" :use (ts-tailroot-four-decodes) :in-theory (union-theories '(member-equal acl2::loghead-identity car-cons cdr-cons
        (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailroot-width
 (implies (and (natp i) (< i 656)) (unsigned-byte-p 10 i))
 :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))
(defthmd ts-tailroot-the-final-square-sum-and-root-follow-the-fitted-controller
 (implies (and (natp i) (< i 656) (unsigned-byte-p 7 pos)) (ts-midrms-step 90 i 0 pos pos))
 :hints (("Goal" :cases ((< i 528)) :use (ts-tailroot-width ts-tailroot-checked-layout
     (:instance ts-tailroot-decode (at (ts-midrms-pc 90 i)))
     (:instance ts-nc-all-nine-instructions-follow-the-reference-control-program (pc (ts-midrms-pc 90 i)) (row (ts-midrms-row i)) (age (ts-midrms-age i)) (ell 0) (limit pos))
     (:instance ts-rc-all-three-root-sites-follow-the-exact-clock-schedule (pc (ts-midrms-pc 90 i)) (age (ts-midrms-age i)) (ell 0) (limit pos)))
   :in-theory (union-theories '(ts-tailroot-layout ts-midrms-step ts-midrms-no-issue ts-midexp-cursor ts-rc-model-step ts-nc-program-step acl2::loghead-identity)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailroot-pc-field(let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(defun ts-tailroot-state-p (s pin prior)
 (let ((env (ts-qn-env pin prior)))
  (and (equal (ts-body-state env) s) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env) (ts-div-safe-flags-p env))))
(local (defthmd ts-tailroot-core-contacts
 (let ((s (ts-body-state env)))
  (implies (and (equal s (ts-midrms-coordinate 90 i 0 pos pos)) (ts-midrms-step 90 i 0 pos pos)
        (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-body-canonical-active-p s) (< (nth 2 s) 99) (unsigned-byte-p 8 (nth 2 s))
        (equal (ts-body-next-coordinate s) (ts-midrms-coordinate 90 (1+ i) 0 pos pos))
        (ts-div-source-ready-p env) (< (svex-eval (ts-launch-observe :pc) env) 99)
        (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env))))
 :hints (("Goal" :use (ts-engine-op-is-the-program-opcode ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil))
     ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks ts-engine-ready-arithmetic-discharges-the-running-clock-condition
     (:instance ts-tailroot-pc-field))
  :in-theory (union-theories '(ts-midrms-step ts-midexp-cursor ts-engine-op ts-iter-extra-contacts-p ts-div-source-ready-p (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailroot-one-uncancelled-clock-preserves-both-engines-and-the-fault-flags
 (implies (and (natp i) (< i 656) (unsigned-byte-p 7 pos)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 i 0 pos pos) p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (ts-tailroot-state-p (ts-midrms-coordinate 90 (1+ i) 0 pos pos) q (ts-row-state-after prior p)))
 :hints (("Goal" :use (ts-tailroot-the-final-square-sum-and-root-follow-the-fitted-controller
       (:instance ts-tailroot-core-contacts (env (ts-qn-env p prior)))
       (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
    :in-theory (union-theories '(ts-tailroot-state-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-tailroot-count (n) (if (zp n) 0 (1+ (ts-tailroot-count (1- n))))))
(local (defthmd ts-tailroot-previous
 (implies (and (posp n) (<= n 656)) (and (natp (1- n)) (<= (1- n) 656) (unsigned-byte-p 10 (1- n))
    (< (1- n) 656) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(defthmd ts-tailroot-one-entry-determines-the-engines-and-fault-flags-through-the-final-root
 (implies (and (natp n) (<= n 656) (unsigned-byte-p 7 pos)
     (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-midrms-coordinate 90 n 0 pos pos) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-tailroot-count n) :in-theory (union-theories '((:induction ts-tailroot-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-tailroot-previous
       (:instance ts-tailroot-one-uncancelled-clock-preserves-both-engines-and-the-fault-flags
         (i (1- n)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-mp-env-at natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd ts-tailroot-first-clear
 (equal (ts-mp-env-at 0 (ts-fb-ticks 8 0 pins) prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-fb-ticks 8 0 pins) (:free (p) (ts-mp-state-at 0 p prior))
            (:free (x xs) (nth 0 (cons x xs))))
    :in-theory (union-theories '(ts-mp-env-at car-cons (:e zp) (:e endp) (:e consp) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailroot-start-coordinate
 (and (equal (ts-midrms-coordinate 90 0 0 pos pos) (ts-nc-coordinate 90 0 0 0 pos pos))
      (implies (unsigned-byte-p 7 pos) (ts-nc-site-p 90 0 0 pos pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-coordinate ts-nc-site-p
    (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-tailroot-final-window
 (let ((clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 656 pins prior)
     (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior))
    (ts-join-window-p pos clear chunks scale (nth 528 pins) (nth 529 pins) (nth 530 pins) (ts-fb-ticks 22 531 pins) (nth 553 pins)
       (ts-fb-ticks 101 554 pins) (nth 655 pins) prior)))
 :hints (("Goal" :use (ts-tailroot-start-coordinate ts-fin-the-head-normalization-prefix-is-on-the-first-656-original-edges)
   :in-theory (union-theories '(ts-tailroot-first-clear ts-join-window-p ts-nc-entry-p ts-pc-normalization-pins-p ts-nc-aligned-p ts-tailroot-state-p
       (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailroot-end-coordinate
 (and (equal (ts-midrms-coordinate 90 656 0 pos pos) (ts-tailgain-coordinate 0 pos))
      (ts-tailgain-prefetched-p (ts-tailgain-coordinate 0 pos) env))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-coordinate ts-rc-coordinate ts-tailgain-coordinate ts-frame-coordinate ts-tailgain-prefetched-p nth
    car-cons cdr-cons (:e mod) (:e floor) (:e <) (:e binary-+) (:e unary--) (:e zp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailroot-den-width
 (implies (unsigned-byte-p 47 x) (unsigned-byte-p 48 x))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-tailroot-den-word
 (equal (ts-rad-value pin prior)
        (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "den_q")) prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-value ts-mp-den ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailroot-den-register
 (equal (ts-rad-value pin prior) (ts-ret-den-value prior))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-den-value ts-tailroot-den-word) (theory 'minimal-theory))))))
(defthmd ts-tailroot-the-656-clock-square-sum-and-root-supply-the-final-gain-entry
 (let ((after (ts-mp-state-at 656 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 656 pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape))
   (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 656 pins) after)))
 :hints (("Goal" :use (ts-fin-the-head-normalization-prefix-is-on-the-first-656-original-edges ts-tailroot-final-window
     ts-tailroot-end-coordinate (:instance ts-tailroot-end-coordinate (env (ts-qn-env (nth 656 pins) (ts-mp-state-at 656 pins prior))))
     (:instance ts-tailroot-one-entry-determines-the-engines-and-fault-flags-through-the-final-root (n 656))
     (:instance ts-tailroot-den-width (x (ts-ret-den-value (ts-mp-state-at 656 pins prior))))
     (:instance ts-join-the-final-square-root-supplies-the-model-divisor-and-first-gain-coordinate
      (clear (ts-fb-ticks 8 0 pins)) (chunks (ts-midhist-scan-rows 64 8 pins)) (scale (ts-fb-ticks 8 520 pins))
      (read (nth 528 pins)) (hold (nth 529 pins)) (issue (nth 530 pins)) (digits (ts-fb-ticks 22 531 pins)) (terminal (nth 553 pins))
      (held (ts-fb-ticks 101 554 pins)) (store (nth 655 pins)) (next (nth 656 pins))))
   :in-theory (union-theories '(ts-tailroot-den-register ts-tailgain-state-p ts-tailroot-state-p (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (include-book "std/lists/nth" :dir :system))
(defthmd ts-tailroot-one-trained-normalizer-entry-supplies-all-10384-square-sum-root-and-gain-clocks
 (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 10384 pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape))
    (ts-fin-gain-ready-p pins prior))
 :hints (("Goal" :use (ts-tailroot-the-656-clock-square-sum-and-root-supply-the-final-gain-entry
     ts-tailgain-the-entry-after-the-root-supplies-all-9728-final-gain-contacts
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656)))
   :in-theory (union-theories '((:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-tailroot-first-pin
 (implies (natp k) (equal (nth 0 (nthcdr k pins)) (nth k pins)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))
(local (defthmd ts-tailroot-original-entry
 (let ((after (ts-mp-state-at 410384 raw start)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 690146 raw start)
       (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 410384 raw) after)
       (ts-ref-x-ram-agrees-p after ram tape))
     (ts-fin-gain-ready-p (nthcdr 410384 raw) after)))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 420768) (pins raw) (prior start))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 410384) (n 10384) (pins raw) (prior start))
    (:instance ts-tailroot-one-trained-normalizer-entry-supplies-all-10384-square-sum-root-and-gain-clocks
      (pins (nthcdr 410384 raw)) (prior (ts-mp-state-at 410384 raw start))))
    :in-theory (union-theories '(ts-tailroot-first-pin (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailroot-the-690146-clock-token-theorem-uses-the-trained-activation-and-engines-at-final-normalization-entry
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 410384 raw) (ts-mp-state-at 410384 raw start))
     (ts-ref-x-ram-agrees-p (ts-mp-state-at 410384 raw start) out tape)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-fin-the-690146-clock-tail-commits-the-trained-token-for-the-words-established-by-the-serial-reset-prefix
      (:instance ts-tailroot-original-entry (start (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx))))
         (ram (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
