; Derive 128 fitted clocks of fixed-divisor scaling, including operand prefetch, load, digits, hold and retirement.
(in-package "SV")
(include-book "fitted-projection-clear-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-ds-domain (pc row ell pos limit)
 (and (member-equal pc '(55 86)) (unsigned-byte-p 6 row) (unsigned-byte-p 3 ell) (< ell 5)
      (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)))
(defun ts-ds-coordinate (pc age row ell pos limit)
 (list 1 0 (if (equal age 128) (1+ pc) pc) (if (equal age 128) 0 age) row 0 0 ell pos limit))
(defun ts-ds-model-step (pc age row ell pos limit)
 (let ((s (ts-ds-coordinate pc age row ell pos limit)))
  (and (equal (car (s14-progress-decode pc pos)) 9) (ts-body-canonical-active-p s)
       (equal (ts-body-next-coordinate s) (ts-ds-coordinate pc (1+ age) row ell pos limit)))))
(defmacro ts-ds-check (pc name)
 `(local (fgl::def-fgl-thm ,name
  (let ((age (loghead 7 age)) (row (loghead 6 row)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
   (implies (ts-ds-domain ,pc row ell pos limit) (ts-ds-model-step ,pc age row ell pos limit))) :rule-classes nil)))
(ts-ds-check 55 ts-ds-model-attention)
(ts-ds-check 86 ts-ds-model-feed-forward)
(defthmd ts-ds-both-fixed-divisors-use-the-reference-128-clock-instruction
 (implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age)) (ts-ds-model-step pc age row ell pos limit))
 :hints (("Goal" :cases ((equal pc 55)) :use (ts-ds-model-attention ts-ds-model-feed-forward)
   :in-theory (union-theories '(ts-ds-domain member-equal acl2::loghead-identity car-cons cdr-cons (:e member-equal) (:e car)
     (:e cdr) (:e equal) (:e consp) (:e endp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-ds-aligned-p (pc age row ell pos limit env)
 (and (equal (ts-body-state env) (ts-ds-coordinate pc age row ell pos limit))
      (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env) (ts-div-safe-flags-p env)))
(local (defthmd ts-ds-the-four-physical-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-ds-coordinate-fields
 (implies (unsigned-byte-p 7 age)
  (let ((s (ts-ds-coordinate pc age row ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 4 s) row) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ds-pc-bounds
 (implies (ts-ds-domain pc row ell pos limit) (and (natp pc) (< pc 99)))
 :hints (("Goal" :in-theory (enable ts-ds-domain member-equal)))))
(local (defthmd ts-ds-current-fields
 (implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age) (ts-ds-aligned-p pc age row ell pos limit env))
   (and (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-launch-observe :pc) env) pc) (equal (svex-eval (ts-launch-observe :age) env) age)
      (equal (ts-engine-op env) 9) (ts-iter-model-active-p nil (ts-body-state env)) (ts-div-source-ready-p env)))
 :hints (("Goal" :use (ts-ds-the-four-physical-cursor-fields ts-ds-coordinate-fields ts-engine-op-is-the-program-opcode
     ts-ds-both-fixed-divisors-use-the-reference-128-clock-instruction)
   :in-theory (union-theories '(ts-ds-model-step ts-ds-aligned-p ts-ds-domain ts-iter-model-active-p ts-div-source-ready-p
       ts-div-source-case member-equal car-cons cdr-cons (:e member-equal) (:e car) (:e cdr) (:e equal) (:e consp) (:e endp))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ds-control-ready
 (implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age)
       (ts-ds-aligned-p pc age row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-engine-active-p env) (ts-engine-ready-p env) (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env)
        (ts-factor-clock-p pc age env)))
 :hints (("Goal" :use (ts-ds-the-four-physical-cursor-fields ts-ds-coordinate-fields ts-ds-current-fields ts-ds-pc-bounds ts-ds-both-fixed-divisors-use-the-reference-128-clock-instruction
    ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks
    (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil))
    ts-engine-ready-arithmetic-discharges-the-running-clock-condition)
   :in-theory (union-theories '(ts-ds-aligned-p ts-ds-model-step ts-factor-clock-p ts-iter-extra-contacts-p ts-div-safe-flags-p
       ts-engine-core-bit ts-div-flag (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ds-one-live-clock-advances-the-division-and-preserves-its-fault-and-engine-invariants
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
       (ts-ds-aligned-p pc age row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-engine-ready-p env) (ts-factor-clock-p pc age env) (ts-ds-aligned-p pc (1+ age) row ell pos limit next))))
 :hints (("Goal" :use ((:instance ts-ds-both-fixed-divisors-use-the-reference-128-clock-instruction)
     (:instance ts-ds-the-four-physical-cursor-fields (env (ts-qn-env p prior))) ts-ds-coordinate-fields
     (:instance ts-ds-current-fields (env (ts-qn-env p prior))) (:instance ts-ds-control-ready (env (ts-qn-env p prior))) ts-ds-pc-bounds
     (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-ds-aligned-p ts-ds-model-step ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after
       car-cons cdr-cons (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-ds-phase (pc age row env)
 (and (ts-pr-clock-p pc age row env)
      (cond ((equal age 2) (and (equal (svex-eval (ts-slow-field nil :busy nil) env) 0)
                                 (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))
            ((equal age 66) (and (ts-qn-running-p env) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)))
            ((and (< 2 age) (< age 66)) (ts-qn-running-p env))
            ((and (< 66 age) (< age 127)) (ts-qn-hold-p env))
            ((equal age 127) (ts-pd-retire-p pc env)) (t t))))
(local (defthmd ts-ds-fitted-row
 (equal (nth 4 (ts-body-state env)) (svex-eval (ts-gain-row) env))
 :hints (("Goal" :in-theory (union-theories '(ts-gain-row ts-body-state nth car-cons cdr-cons (:e car) (:e cdr)
       (:e equal) (:e consp) (:e zp) (:e endp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthm ts-ds-age-arithmetic
 (implies (unsigned-byte-p 7 age)
  (and (implies (equal age 66) (equal (- age 3) 63))
       (implies (and (< 2 age) (<= age 66)) (and (not (< (- age 3) 0)) (< (- age 3) 64)))
       (implies (< 66 age) (not (< (- age 3) 64)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ds-age-derives-the-fitted-divider-and-prefetch-contacts
 (implies (and (ts-ds-domain pc row ell pos limit) (unsigned-byte-p 7 age) (ts-ds-aligned-p pc age row ell pos limit env)
          (equal (svex-eval (ts-control-cancel-form) env) 0))
  (ts-ds-phase pc age row env))
 :hints (("Goal" :use (ts-ds-control-ready ts-ds-current-fields ts-ds-fitted-row ts-ds-age-arithmetic ts-ds-coordinate-fields
       ts-ds-the-four-physical-cursor-fields)
    :cases ((equal pc 55))
    :in-theory (union-theories '(ts-ds-phase ts-ds-aligned-p ts-ds-domain ts-pr-clock-p ts-pd-retire-p ts-qn-running-p ts-qn-hold-p
       ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-engine-ready-p ts-div-safe-flags-p
       ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag member-equal car-cons cdr-cons
       (:e member-equal) (:e consp) (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ds-pin-history-p (pc age row pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) t
  (and (ts-qn-bits-p (car pins)) (ts-ds-phase pc age row (ts-qn-env (car pins) prior))
       (ts-ds-pin-history-p pc (1+ age) row (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-ds-prefix-has-a-current-age
 (implies (and (natp age) (natp stop) (<= stop 128) (consp pins) (equal (+ age (len pins)) stop))
   (and (unsigned-byte-p 7 age) (natp (1+ age)) (equal (+ (1+ age) (len (cdr pins))) stop)))
 :hints (("Goal" :expand (len pins) :in-theory (enable unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(local (defthm ts-ds-empty-interval-reaches-its-end
 (implies (and (natp age) (not (consp pins)) (equal (+ age (len pins)) stop)) (equal age stop))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp) :do-not-induct t))))
(defthmd ts-ds-one-division-entry-determines-the-entire-clock-history
 (implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-ds-domain pc row ell pos limit) (ts-clearing-clock-pins-p pins prior)
       (ts-ds-aligned-p pc age row ell pos limit (ts-qn-env (car (append pins future)) prior)))
    (and (ts-ds-pin-history-p pc age row pins prior)
         (ts-ds-aligned-p pc stop row ell pos limit (ts-qn-env (car future) (ts-row-replay pins prior)))))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-clearing-clock-pins-p ts-ds-pin-history-p
          ts-factor-rising-env ts-qn-bits-p ts-qn-env ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/1" :use (ts-ds-empty-interval-reaches-its-end))
   ("Subgoal *1/2" :use (ts-ds-prefix-has-a-current-age
        (:instance ts-ds-age-derives-the-fitted-divider-and-prefetch-contacts (env (ts-qn-env (car pins) prior)))
        (:instance ts-ds-one-live-clock-advances-the-division-and-preserves-its-fault-and-engine-invariants (p (car pins)) (q (car (append (cdr pins) future)))))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthm ts-ds-successor-plus-tail-length
 (implies (and (natp slot) (consp pins)) (and (natp (1+ slot)) (equal (+ (1+ slot) (len (cdr pins))) (+ slot (len pins)))))
 :rule-classes nil :hints (("Goal" :expand (len pins) :in-theory (enable natp)))))
(local (defthm ts-ds-empty-prefix-leaves-the-slot
 (implies (and (natp slot) (not (consp pins))) (equal (+ slot (len pins)) slot))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp)))))
(defthmd ts-ds-split-clock-history-at-a-prefix
 (implies (natp slot)
   (equal (ts-ds-pin-history-p pc slot row (append pins tail) prior)
      (and (ts-ds-pin-history-p pc slot row pins prior)
           (ts-ds-pin-history-p pc (+ slot (len pins)) row tail (ts-row-replay pins prior)))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-row-replay ts-ds-pin-history-p binary-append endp
                car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use (ts-ds-empty-prefix-leaves-the-slot))
    ("Subgoal *1/2" :use (ts-ds-successor-plus-tail-length) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ds-digit-and-wait-interval-bounds
 (implies (and (natp slot) (consp pins))
   (and (implies (and (<= 3 slot) (<= (+ slot (len pins)) 66))
           (and (< 2 slot) (< slot 66) (not (equal slot 2)) (not (equal slot 66)) (<= 3 (1+ slot))))
        (implies (and (<= 67 slot) (<= (+ slot (len pins)) 127))
           (and (< 66 slot) (< slot 127) (< 2 slot) (not (equal slot 66)) (<= 67 (1+ slot))))))
 :hints (("Goal" :expand (len pins) :in-theory (enable natp) :do-not-induct t))))
(defthmd ts-ds-the-running-and-hold-subwindows-have-the-required-controls
 (implies (and (natp slot) (ts-ds-pin-history-p pc slot row pins prior))
  (and (implies (and (<= 3 slot) (<= (+ slot (len pins)) 66)) (ts-qn-running-pins-p pins prior))
       (implies (and (<= 67 slot) (<= (+ slot (len pins)) 127)) (ts-qn-held-pins-p pins prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
        :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-ds-pin-history-p ts-qn-running-pins-p
             ts-qn-held-pins-p ts-qn-bits-p ts-qn-env endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
             (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-ds-successor-plus-tail-length ts-ds-digit-and-wait-interval-bounds)
        :in-theory (union-theories '(ts-ds-pin-history-p ts-qn-running-pins-p ts-qn-held-pins-p ts-ds-phase
             ts-qn-bits-p ts-qn-env endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ds-the-126-clocks-of-division-satisfy-the-complete-window
 (implies (and (equal (len digits) 63) (equal (len held) 60) (member-equal pc '(55 86))
               (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-qn-env issue prior))))
               (ts-ds-pin-history-p pc 2 row (ts-qn-window-pins issue digits terminal held store) prior))
          (ts-pd-window-p pc issue digits terminal held store prior))
 :hints (("Goal" :use (
   (:instance ts-ds-the-running-and-hold-subwindows-have-the-required-controls (slot 3)
         (pins digits) (prior (ts-row-state-after prior issue)))
   (:instance ts-ds-the-running-and-hold-subwindows-have-the-required-controls (slot 67)
         (pins held) (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   :expand ((:free (n a b st) (ts-ds-pin-history-p pc n row (cons a b) st)) (:free (n st) (ts-ds-pin-history-p pc n row nil st)))
   :in-theory (union-theories '(ts-ds-split-clock-history-at-a-prefix ts-qn-window-pins ts-pd-window-p ts-ds-phase ts-pd-request-p ts-pr-clock-p ts-qn-env
            endp car-cons cdr-cons (:e endp) (:e consp) (:e <) (:e natp) (:e binary-+) (:e car) (:e cdr) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ds-phase-observes-the-running-instruction
 (implies (ts-ds-phase pc age row env) (equal (svex-eval (ts-launch-observe :pc) env) pc))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-phase ts-pr-clock-p ts-factor-clock-p) (theory 'minimal-theory))))))
(local (defthmd ts-ds-every-division-clock-preserves-the-output-ram
 (implies (ts-ds-pin-history-p pc age row pins prior) (ts-pr-division-rows-hold-p pc pins prior))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-ds-pin-history-p ts-pr-division-rows-hold-p
       ts-ds-phase-observes-the-running-instruction endp) (theory 'minimal-theory))))))
(defun ts-ds-aux-at-issue (pc issue read hold prior)
 (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-qn-env issue (ts-pr-fetch-state read hold prior))))))
(defthmd ts-ds-the-128-clock-division-history-establishes-prefetch-running-hold-and-retirement
 (let ((pins (ts-pr-division-pins read hold issue digits terminal held store)))
 (implies (and (member-equal pc '(55 86)) (equal (len digits) 63) (equal (len held) 60)
      (ts-ds-aux-at-issue pc issue read hold prior) (ts-ds-pin-history-p pc 0 row pins prior))
   (and (ts-pr-prefetch-p pc row read hold prior)
        (ts-pd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc pins prior))))
 :hints (("Goal" :use ((:instance ts-ds-the-126-clocks-of-division-satisfy-the-complete-window (prior (ts-pr-fetch-state read hold prior)))
       (:instance ts-ds-every-division-clock-preserves-the-output-ram (age 0) (pins (ts-pr-division-pins read hold issue digits terminal held store))))
  :expand ((:free (n p ps st) (ts-ds-pin-history-p pc n row (cons p ps) st)))
  :in-theory (union-theories '(ts-ds-aux-at-issue ts-pr-fetch-state ts-pr-prefetch-p ts-factor-rising-env ts-ds-phase ts-pr-division-pins
     car-cons cdr-cons endp (:e endp) (:e consp) (:e natp) (:e binary-+) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ds-division-pins-have-128-edges
 (implies (and (equal (len digits) 63) (equal (len held) 60))
   (equal (len (ts-pr-division-pins read hold issue digits terminal held store)) 128))
 :hints (("Goal" :in-theory (union-theories '(ts-pr-division-pins ts-qn-window-pins len acl2::len-of-append
    (:e len) (:e binary-+) car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ds-first-pin-of-the-division
 (equal (car (append (ts-pr-division-pins read hold issue digits terminal held store) future)) read)
 :hints (("Goal" :in-theory (union-theories '(ts-pr-division-pins binary-append endp car-cons cdr-cons (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory))))))
(local (defthmd ts-ds-end-is-the-clipping-entry
 (implies (and (ts-ds-domain pc row ell pos limit) (ts-ds-aligned-p pc 128 row ell pos limit env))
   (and (ts-mc-site-p (1+ pc) row 0 ell pos limit) (ts-mc-aligned-p (1+ pc) 0 row 0 ell pos limit env)
        (ts-div-safe-flags-p env)))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-domain ts-ds-aligned-p ts-ds-coordinate ts-mc-aligned-p ts-mc-coordinate ts-mc-site-p ts-mc-columns
      member-equal car-cons cdr-cons (:e unsigned-byte-p) (:e member-equal) (:e binary-+) (:e <) (:e car)
      (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ds-one-reached-division-supplies-the-entire-numerical-window-and-the-clipping-entry
 (let* ((pins (ts-pr-division-pins read hold issue digits terminal held store)) (after (ts-row-replay pins prior)))
 (implies (and (ts-ds-domain pc row ell pos limit) (equal (len digits) 63) (equal (len held) 60)
      (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env read prior))
      (ts-clearing-clock-pins-p pins prior) (ts-ds-aux-at-issue pc issue read hold prior))
   (and (ts-pr-prefetch-p pc row read hold prior) (ts-pd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc pins prior) (ts-mc-site-p (1+ pc) row 0 ell pos limit)
        (ts-mc-aligned-p (1+ pc) 0 row 0 ell pos limit (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after)))))
 :hints (("Goal" :use (ts-ds-division-pins-have-128-edges ts-ds-the-128-clock-division-history-establishes-prefetch-running-hold-and-retirement
     (:instance ts-ds-one-division-entry-determines-the-entire-clock-history (age 0) (stop 128) (future (list next))
       (pins (ts-pr-division-pins read hold issue digits terminal held store)))
     (:instance ts-ds-end-is-the-clipping-entry (env (ts-qn-env next (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))))
    :in-theory (union-theories '(ts-ds-domain ts-ds-first-pin-of-the-division car-cons (:e natp) (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
