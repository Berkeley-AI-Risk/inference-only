; Derive the final gain controller and arithmetic readiness on the original clock history.
(in-package "SV")
(include-book "fitted-trained-fifth-layer-to-sampled-commit-flat-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-tailgain-coordinate (i pos)
 (if (equal i 9728) (ts-frame-after-row 63 pos)
     (ts-frame-coordinate (mod i 152) (floor i 152) pos)))
(defun ts-tailgain-layout (i pos)
 (let* ((s (ts-tailgain-coordinate i pos)) (pc (nth 2 s)) (age (nth 3 s)))
  (and (ts-body-canonical-active-p s) (ts-midexp-cursor s)
       (equal (ts-body-next-coordinate s) (ts-tailgain-coordinate (1+ i) pos))
       (not (member-equal pc *ts-ret-den-writers*))
       (implies (ts-div-source-case pc) (equal (ts-div-source-case pc) :den))
       (implies (equal (ts-div-source-case pc) :den) (equal pc 96))
       (unsigned-byte-p 7 age))))
(defun ts-tailgain-index-layout (i pos)
 (let* ((j (mod i 152)) (r (floor i 152)) (s (ts-tailgain-coordinate i pos)) (pc (nth 2 s)))
  (and (unsigned-byte-p 8 j) (< j 152) (unsigned-byte-p 6 r)
       (equal s (ts-frame-coordinate j r pos))
       (equal (ts-tailgain-coordinate (1+ i) pos)
          (if (< j 151) (ts-frame-coordinate (1+ j) r pos) (ts-frame-after-row r pos)))
       (member-equal pc '(94 95 96 97)) (unsigned-byte-p 8 pc) (< pc 99) (unsigned-byte-p 7 (nth 3 s))
       (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 8 s) pos))))
(local (fgl::def-fgl-thm ts-tailgain-index-check
 (let ((i (loghead 14 i)) (pos (loghead 7 pos))) (implies (< i 9728) (ts-tailgain-index-layout i pos))) :rule-classes nil))
(local (defthmd ts-tailgain-width
 (implies (and (natp i) (< i 9728)) (unsigned-byte-p 14 i))
 :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))

(defun ts-tailgain-operation (at pos)
 (and (not (equal (car (s14-progress-decode at pos)) 2)) (not (member-equal at *ts-ret-den-writers*))
      (implies (ts-div-source-case at) (equal (ts-div-source-case at) :den))
      (implies (equal (ts-div-source-case at) :den) (equal at 96))))
(local (fgl::def-fgl-thm ts-tailgain-four-ops
 (let ((p (loghead 7 pos))) (and (ts-tailgain-operation 94 p) (ts-tailgain-operation 95 p) (ts-tailgain-operation 96 p) (ts-tailgain-operation 97 p))) :rule-classes nil))
(local (defthmd ts-tailgain-decode
 (implies (and (member-equal at '(94 95 96 97)) (unsigned-byte-p 7 pos)) (ts-tailgain-operation at pos))
 :hints (("Goal" :use (ts-tailgain-four-ops)
    :in-theory (union-theories '(member-equal acl2::loghead-identity car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailgain-all-9728-final-gain-instruction-coordinates-use-the-fitted-controller
 (implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728)) (ts-tailgain-layout i pos))
 :hints (("Goal" :use (ts-tailgain-width ts-tailgain-index-check (:instance ts-tailgain-decode (at (nth 2 (ts-tailgain-coordinate i pos))))
   (:instance ts-frame-one-step-for-every-instruction-and-age (slot (mod i 152)) (row (floor i 152))))
   :in-theory (union-theories '(ts-frame-slot-p ts-frame-one-sized-step ts-tailgain-index-layout ts-tailgain-layout ts-tailgain-operation
        ts-midexp-cursor acl2::loghead-identity) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defun ts-tailgain-prefetched-p (s env)
 (implies (and (equal (nth 2 s) 96) (member-equal (nth 3 s) '(1 2)))
     (equal (svex-eval (ts-div-source :den) env) (svex-eval (ts-mp-den t nil) env))))
(defun ts-tailgain-state-p (s pin prior)
 (let ((env (ts-qn-env pin prior)))
  (and (equal (ts-body-state env) s) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env) (ts-div-safe-flags-p env)
       (posp (ts-rad-value pin prior)) (unsigned-byte-p 48 (ts-rad-value pin prior)) (ts-tailgain-prefetched-p s env))))
(local (defthmd ts-tailgain-den-path
 (equal (ts-div-source :den) (ts-mp-den nil nil))
 :hints (("Goal" :in-theory (enable ts-div-source ts-mp-den)))))
(local (defthmd ts-tailgain-den-prefetch-edges
 (let* ((e (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p))))
  (and (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 96 0 e) (unsigned-byte-p 48 (ts-rad-value p prior)))
      (equal (svex-eval (ts-div-source :den) next) (ts-rad-value p prior)))
       (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 96 1 e) (unsigned-byte-p 48 (svex-eval (ts-div-source :den) e)))
      (equal (svex-eval (ts-div-source :den) next) (svex-eval (ts-div-source :den) e)))))
 :hints (("Goal" :use (ts-mp-clock-96-0-fetch-den ts-mp-clock-96-1-hold-den)
   :in-theory (union-theories '(ts-tailgain-den-path ts-factor-rising-env ts-rad-value ts-mp-kind-known-p ts-mp-field ts-mp-source
     (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailgain-four-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-tailgain-entry-ready
 (let* ((env (ts-qn-env p prior)) (s (ts-tailgain-coordinate i pos)) (pc (nth 2 s)) (age (nth 3 s)))
  (implies (and (ts-tailgain-layout i pos) (ts-tailgain-state-p s p prior) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-engine-ready-p env) (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env)
      (ts-factor-clock-p pc age env) (ts-div-source-ready-p env)
      (equal (svex-eval (ts-launch-observe :pc) env) pc) (unsigned-byte-p 8 pc) (< pc 99)
      (not (member-equal pc *ts-ret-den-writers*)))))
 :hints (("Goal" :use ((:instance ts-tailgain-four-fields (env (ts-qn-env p prior)))
     (:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env p prior)))
     (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil) (env (ts-qn-env p prior)))
     (:instance ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks (env (ts-qn-env p prior)))
     (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-tailgain-layout ts-tailgain-state-p ts-midexp-cursor ts-tailgain-prefetched-p ts-rad-value ts-factor-clock-p
     ts-div-source-ready-p ts-iter-extra-contacts-p ts-div-safe-flags-p ts-div-flag ts-engine-core-bit ts-engine-op posp
     member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defun ts-tailgain-fetch-transition (i pos)
 (let ((s (ts-tailgain-coordinate i pos)) (next (ts-tailgain-coordinate (1+ i) pos)))
   (implies (and (equal (nth 2 next) 96) (member-equal (nth 3 next) '(1 2)))
     (and (equal (nth 2 s) 96) (if (equal (nth 3 next) 1) (equal (nth 3 s) 0) (equal (nth 3 s) 1))))))
(local (fgl::def-fgl-thm ts-tailgain-checked-fetch
 (let ((i (loghead 14 i)) (pos (loghead 7 pos))) (implies (< i 9728) (ts-tailgain-fetch-transition i pos))) :rule-classes nil))
(local (defthmd ts-tailgain-next-fetch
 (implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728)) (ts-tailgain-fetch-transition i pos))
 :hints (("Goal" :use (ts-tailgain-width ts-tailgain-checked-fetch) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-tailgain-retain-and-fetch
 (let* ((s (ts-tailgain-coordinate i pos)) (next (ts-tailgain-coordinate (1+ i) pos)) (after (ts-row-state-after prior p)))
  (implies (and (ts-tailgain-layout i pos) (ts-tailgain-fetch-transition i pos) (ts-tailgain-state-p s p prior) (ts-qn-bits-p p)
         (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (and (equal (ts-rad-value q after) (ts-rad-value p prior)) (ts-tailgain-prefetched-p next (ts-qn-env q after)))))
 :hints (("Goal" :use (ts-tailgain-entry-ready ts-tailgain-den-prefetch-edges ts-ret-only-six-instructions-can-overwrite-a-defined-denominator)
   :in-theory (union-theories '(ts-tailgain-fetch-transition ts-tailgain-state-p ts-tailgain-prefetched-p ts-rad-value
     member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailgain-one-final-gain-clock-advances-the-controller-and-arithmetic-engines
 (let ((s (ts-tailgain-coordinate i pos)) (next (ts-tailgain-coordinate (1+ i) pos)))
  (implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728) (ts-tailgain-state-p s p prior) (ts-qn-bits-p p)
     (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-engine-ready-p (ts-qn-env p prior)) (ts-tailgain-state-p next q (ts-row-state-after prior p)))))
 :hints (("Goal" :use (ts-tailgain-next-fetch ts-tailgain-retain-and-fetch ts-tailgain-all-9728-final-gain-instruction-coordinates-use-the-fitted-controller
    ts-tailgain-entry-ready
    (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-tailgain-layout ts-tailgain-state-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits
      (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-tailgain-walk (n i k)
 (if (zp n) (list i k) (ts-tailgain-walk (1- n) (1+ i) (1+ k)))))
(local (defthmd ts-tailgain-index-arithmetic
 (implies (and (natp i) (natp k) (posp n) (<= (+ i n) 9728))
   (and (natp (1+ i)) (natp (1+ k)) (natp (1- n)) (natp (+ k n)) (< k (+ k n)) (<= k (+ k n)) (< i 9728)
        (equal (+ (1+ i) (1- n)) (+ i n)) (equal (+ (1+ k) (1- n)) (+ k n))))))
(local (defthmd ts-tailgain-next-state
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(defthmd ts-tailgain-a-single-entry-establishes-engine-readiness-through-the-entire-final-gain-interval
 (implies (and (natp n) (natp i) (natp k) (<= (+ i n) 9728) (unsigned-byte-p 7 pos)
    (ts-tailgain-state-p (ts-tailgain-coordinate i pos) (nth k pins) (ts-mp-state-at k pins prior))
    (ts-nc-live-window-p (+ k n) pins prior))
  (ts-run-contacts-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-tailgain-walk n i k)
    :in-theory (union-theories '((:induction ts-tailgain-walk) ts-fb-ticks ts-run-contacts-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-tailgain-index-arithmetic
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ k n)) (i k))
      (:instance ts-tailgain-one-final-gain-clock-advances-the-controller-and-arithmetic-engines
        (p (nth k pins)) (q (nth (1+ k) pins)) (prior (ts-mp-state-at k pins prior))))
    :expand ((ts-fb-ticks n k pins) (:free (p ps) (ts-run-contacts-p (cons p ps) (ts-mp-state-at k pins prior))))
    :in-theory (union-theories '(ts-tailgain-next-state ts-qn-bits-p ts-qn-env ts-mp-env-at car-cons cdr-cons endp natp posp zp (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-fb-ticks ts-run-contacts-p natp zp (:e zp) (:e endp)) (theory 'minimal-theory)))))
(defthmd ts-tailgain-the-entry-after-the-root-supplies-all-9728-final-gain-contacts
 (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 10384 pins prior)
      (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 656 pins) (ts-mp-state-at 656 pins prior)))
   (ts-fin-gain-ready-p pins prior))
 :hints (("Goal" :use ((:instance ts-tailgain-a-single-entry-establishes-engine-readiness-through-the-entire-final-gain-interval (n 9728) (i 0) (k 656)))
   :in-theory (union-theories '(ts-fin-gain-ready-p ts-tailgain-state-p ts-mp-env-at (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-tailgain-last-entry
 (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 690146 raw start)
     (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 411040 raw) (ts-mp-state-at 411040 raw start)))
   (ts-fin-gain-ready-p (nthcdr 410384 raw) (ts-mp-state-at 410384 raw start)))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 690146) (i 420768) (pins raw) (prior start))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 410384) (n 10384) (pins raw) (prior start))
    (:instance ts-tailgain-the-entry-after-the-root-supplies-all-9728-final-gain-contacts
      (pins (nthcdr 410384 raw)) (prior (ts-mp-state-at 410384 raw start))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
    (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-tailgain-the-690146-clock-trained-token-theorem-requires-only-one-final-gain-entry
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 411040 raw) (ts-mp-state-at 411040 raw start))
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-fin-the-690146-clock-tail-commits-the-trained-token-for-the-words-established-by-the-serial-reset-prefix
    (:instance ts-tailgain-last-entry (start (ts-row-replay prefix (ts-row-state-after powerup (list 0 first-rx))))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
