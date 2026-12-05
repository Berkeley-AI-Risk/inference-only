; Derive the entire square-root window from one reached instruction and an uncancelled trace.
(in-package "SV")
(include-book "fitted-normalization-root" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The program schedules the same 128 clocks at all three root sites.
(defun ts-rc-site-p (pc ell pos limit)
 (and (member-equal pc '(5 62 93)) (unsigned-byte-p 3 ell) (< ell 5)
      (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
      (implies (equal pc 93) (and (equal ell 0) (equal pos limit)))))
(defun ts-rc-coordinate (pc age ell pos limit)
 (list 1 0 (if (equal age 128) (1+ pc) pc) (if (equal age 128) 0 age) 0 0 0 ell pos limit))
(defun ts-rc-model-step (pc age ell pos limit)
 (let ((s (ts-rc-coordinate pc age ell pos limit)))
   (and (equal (car (s14-progress-decode pc pos)) 11) (ts-body-canonical-active-p s)
        (equal (ts-body-next-coordinate s) (ts-rc-coordinate pc (1+ age) ell pos limit)))))
(defmacro ts-rc-check-site (pc name)
 `(local (fgl::def-fgl-thm ,name
   (let ((a (loghead 7 age)) (e (loghead 3 ell)) (p (loghead 7 pos)) (l (loghead 7 limit)))
    (implies (ts-rc-site-p ,pc e p l) (ts-rc-model-step ,pc a e p l)))
   :rule-classes nil)))
(ts-rc-check-site 5 ts-rc-model-step-five)
(ts-rc-check-site 62 ts-rc-model-step-sixty-two)
(ts-rc-check-site 93 ts-rc-model-step-ninety-three)
(defthmd ts-rc-all-three-root-sites-follow-the-exact-clock-schedule
 (implies (and (ts-rc-site-p pc ell pos limit) (unsigned-byte-p 7 age))
          (ts-rc-model-step pc age ell pos limit))
 :hints (("Goal" :cases ((equal pc 5) (equal pc 62))
   :use (ts-rc-model-step-five ts-rc-model-step-sixty-two ts-rc-model-step-ninety-three)
   :in-theory (union-theories '(ts-rc-site-p member-equal acl2::loghead-identity
           (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e equal) (:e consp) (:e endp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; The core and root status at one instruction age determine its arithmetic controls.
(local (defthmd ts-rc-the-four-physical-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-rc-coordinate-fields
 (implies (unsigned-byte-p 7 age)
  (let ((s (ts-rc-coordinate pc age ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-rc-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rc-pc-bounds
 (implies (ts-rc-site-p pc ell pos limit) (and (< pc 99) (member-equal pc '(5 62 93))))
 :hints (("Goal" :in-theory (enable ts-rc-site-p)))))
(local (defthmd ts-rc-the-program-state-selects-the-root-unit
 (implies (and (ts-rc-site-p pc ell pos limit) (unsigned-byte-p 7 age)
               (equal (ts-body-state env) (ts-rc-coordinate pc age ell pos limit)))
  (and (ts-iter-model-active-p t (ts-body-state env)) (equal (ts-engine-op env) 11)
       (equal (svex-eval (ts-launch-observe :pc) env) pc) (equal (svex-eval (ts-launch-observe :age) env) age)
       (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)))
 :hints (("Goal" :use (ts-rc-the-four-physical-cursor-fields ts-rc-coordinate-fields
                       ts-rc-all-three-root-sites-follow-the-exact-clock-schedule ts-engine-op-is-the-program-opcode)
    :in-theory (union-theories '(ts-rc-model-step ts-iter-model-active-p ts-rc-coordinate-fields) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defun ts-rc-phase (age env)
 (cond ((equal age 0) (ts-rad-site-p 0 env)) ((equal age 1) (ts-rad-site-p 1 env))
       ((equal age 2) (ts-rad-issue-p env))
       ((< age 25) (ts-rad-running-p env))
       ((equal age 25) (and (ts-rad-running-p env) (equal (svex-eval (ts-slow-field t :iteration nil) env) 22)))
       ((< age 127) (ts-rad-hold-p env))
       (t (ts-rad-store-p env))))
(local (defthm ts-rc-age-ranges
 (implies (unsigned-byte-p 7 age)
   (and (equal (< (- age 3) 23) (< age 26)) (equal (< 25 age) (not (< age 26)))
        (implies (and (not (equal age 0)) (not (equal age 1)) (not (equal age 2))) (< 2 age))
        (implies (not (< age 127)) (equal age 127))))
 :rule-classes nil
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defthmd ts-rc-one-root-age-derives-the-datapath-phase-and-ready-contact
 (implies (and (ts-rc-site-p pc ell pos limit) (unsigned-byte-p 7 age)
    (equal (ts-body-state env) (ts-rc-coordinate pc age ell pos limit))
    (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-iter-agrees-p t env))
  (and (ts-engine-ready-p env) (ts-rc-phase age env)))
 :hints (("Goal" :use (ts-rc-age-ranges ts-rc-pc-bounds ts-rc-the-program-state-selects-the-root-unit ts-rc-coordinate-fields)
   :in-theory (union-theories '(ts-rc-phase ts-rad-site-p ts-rad-issue-p ts-rad-store-p ts-rad-hold-p ts-rad-running-p
      ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-engine-ready-p ts-slow-field ts-slow-name
      ts-slow-width ts-engine-core-bit ts-rc-coordinate-fields
      car-cons cdr-cons (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Carry the core cursor and root schedule through successive physical clock edges.
(defun ts-rc-aligned-p (pc age ell pos limit pin prior)
 (let ((env (ts-qn-env pin prior)))
   (and (equal (ts-body-state env) (ts-rc-coordinate pc age ell pos limit)) (ts-iter-agrees-p t env))))
(defthmd ts-rc-an-uncancelled-clock-advances-the-root-and-program-together
 (let ((env (ts-qn-env p prior)))
  (implies (and (ts-rc-site-p pc ell pos limit) (unsigned-byte-p 7 age) (ts-rc-aligned-p pc age ell pos limit p prior)
                  (ts-qn-bits-p p) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-rc-phase age env)
         (ts-rc-aligned-p pc (1+ age) ell pos limit q (ts-row-state-after prior p)))))
 :hints (("Goal" :use (ts-rc-all-three-root-sites-follow-the-exact-clock-schedule ts-rc-coordinate-fields ts-rc-pc-bounds
      (:instance ts-rc-one-root-age-derives-the-datapath-phase-and-ready-contact (env (ts-qn-env p prior)))
      (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
      (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-qn-env p prior)))
      (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
      (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t)
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-rc-aligned-p ts-rc-model-step ts-qn-env ts-qn-bits-p ts-row-state-after
                      car-cons cdr-cons (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-rc-pin-history-p (age pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) t
  (and (ts-qn-bits-p (car pins)) (ts-rc-phase age (ts-qn-env (car pins) prior))
       (ts-rc-pin-history-p (1+ age) (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-rc-prefix-has-a-current-age
 (implies (and (natp age) (natp stop) (<= stop 128) (consp pins) (equal (+ age (len pins)) stop))
   (and (unsigned-byte-p 7 age) (natp (1+ age)) (equal (+ (1+ age) (len (cdr pins))) stop)))
 :hints (("Goal" :expand (len pins) :in-theory (enable unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(local (defthm ts-rc-empty-interval-reaches-its-end
 (implies (and (natp age) (not (consp pins)) (equal (+ age (len pins)) stop)) (equal age stop))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp) :do-not-induct t))))
(defthmd ts-rc-one-root-entry-determines-the-entire-clock-history
 (implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-rc-site-p pc ell pos limit) (ts-clearing-clock-pins-p pins prior)
       (ts-rc-aligned-p pc age ell pos limit (car (append pins future)) prior))
    (and (ts-rc-pin-history-p age pins prior)
         (ts-rc-aligned-p pc stop ell pos limit (car future) (ts-row-replay pins prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-clearing-clock-pins-p ts-rc-pin-history-p
          ts-qn-bits-p ts-qn-env ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/1" :use (ts-rc-empty-interval-reaches-its-end))
   ("Subgoal *1/2" :use (ts-rc-prefix-has-a-current-age
        (:instance ts-rc-an-uncancelled-clock-advances-the-root-and-program-together (p (car pins)) (q (car (append (cdr pins) future)))))
    :do-not '(preprocess) :do-not-induct t)))

; Apply the reached clock sequence to the numerical theorem.
(local (defthm ts-rc-successor-plus-tail-length
 (implies (and (natp slot) (consp pins)) (and (natp (1+ slot)) (equal (+ (1+ slot) (len (cdr pins))) (+ slot (len pins)))))
 :rule-classes nil :hints (("Goal" :expand (len pins) :in-theory (enable natp)))))
(local (defthm ts-rc-empty-prefix-leaves-the-slot
 (implies (and (natp slot) (not (consp pins))) (equal (+ slot (len pins)) slot))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp)))))
(defthmd ts-rc-split-clock-history-at-a-prefix
 (implies (natp slot)
   (equal (ts-rc-pin-history-p slot (append pins tail) prior)
      (and (ts-rc-pin-history-p slot pins prior)
           (ts-rc-pin-history-p (+ slot (len pins)) tail (ts-row-replay pins prior)))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-row-replay ts-rc-pin-history-p binary-append endp
                car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use (ts-rc-empty-prefix-leaves-the-slot))
    ("Subgoal *1/2" :use (ts-rc-successor-plus-tail-length) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rc-digit-and-hold-bounds
 (implies (and (natp slot) (consp pins))
   (and (implies (and (<= 3 slot) (<= (+ slot (len pins)) 25))
           (and (< 2 slot) (< slot 25) (not (equal slot 0)) (not (equal slot 1)) (not (equal slot 2)) (<= 3 (1+ slot))))
        (implies (and (<= 26 slot) (<= (+ slot (len pins)) 127))
           (and (< 25 slot) (< slot 127) (not (< slot 25)) (not (equal slot 25))
                (not (equal slot 0)) (not (equal slot 1)) (not (equal slot 2)) (<= 26 (1+ slot)))) ))
 :hints (("Goal" :expand (len pins) :in-theory (enable natp) :do-not-induct t))))
(local (defthmd ts-rc-running-and-held-intervals
 (implies (and (natp slot) (ts-rc-pin-history-p slot pins prior))
  (and (implies (and (<= 3 slot) (<= (+ slot (len pins)) 25)) (ts-rad-running-pins-p pins prior))
       (implies (and (<= 26 slot) (<= (+ slot (len pins)) 127)) (ts-rad-holds-p pins prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
        :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-rc-pin-history-p ts-rad-running-pins-p
             ts-rad-holds-p endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
             (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-rc-successor-plus-tail-length ts-rc-digit-and-hold-bounds)
        :in-theory (union-theories '(ts-rc-pin-history-p ts-rad-running-pins-p ts-rad-holds-p ts-rc-phase
              endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rc-phases-supply-the-128-clock-arithmetic-window
 (implies (and (equal (len digits) 22) (equal (len held) 101)
        (ts-rc-pin-history-p 0 (ts-rad-window-pins read hold issue digits terminal held store) prior))
   (ts-rad-window-p read hold issue digits terminal held store prior))
 :hints (("Goal" :use (
    (:instance ts-rc-running-and-held-intervals (slot 3) (pins digits)
       (prior (ts-row-state-after (ts-row-state-after (ts-row-state-after prior read) hold) issue)))
    (:instance ts-rc-running-and-held-intervals (slot 26) (pins held)
       (prior (ts-rad-completed issue digits terminal (ts-row-state-after (ts-row-state-after prior read) hold)))))
    :expand ((:free (n a b st) (ts-rc-pin-history-p n (cons a b) st)) (:free (n st) (ts-rc-pin-history-p n nil st)))
    :in-theory (union-theories '(ts-rc-split-clock-history-at-a-prefix ts-rad-window-pins ts-rad-window-p
      ts-rad-digit-window-p ts-rad-completed ts-rc-phase
      endp car-cons cdr-cons (:e endp) (:e consp) (:e <) (:e natp) (:e binary-+) (:e car) (:e cdr) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rc-length-of-appended-windows
 (equal (len (append a b)) (+ (len a) (len b)))
 :hints (("Goal" :induct (len a) :in-theory (enable len binary-append)))))
(local (defthmd ts-rc-layout-of-128-root-clocks
 (let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (equal (len digits) 22) (equal (len held) 101))
   (and (equal (len pins) 128) (equal (car (append pins future)) read))))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-window-pins ts-rc-length-of-appended-windows binary-append len endp
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e len) (:e binary-+) (:e equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rc-a-single-program-entry-establishes-all-square-root-controls
 (let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (ts-rc-site-p pc ell pos limit) (equal (len digits) 22) (equal (len held) 101)
        (ts-clearing-clock-pins-p pins prior) (ts-rc-aligned-p pc 0 ell pos limit read prior))
   (and (ts-rad-window-p read hold issue digits terminal held store prior)
        (ts-rc-aligned-p pc 128 ell pos limit next (ts-row-replay pins prior)))))
 :hints (("Goal" :use ((:instance ts-rc-one-root-entry-determines-the-entire-clock-history
       (age 0) (stop 128) (pins (ts-rad-window-pins read hold issue digits terminal held store)) (future (list next)))
       (:instance ts-rc-layout-of-128-root-clocks (future (list next)))
       ts-rc-phases-supply-the-128-clock-arithmetic-window)
    :in-theory (union-theories '(car-cons (:e natp) (:e integerp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rc-a-reached-root-instruction-writes-the-reference-square-root
 (let ((rad (ts-rad-value read prior)) (pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (ts-rc-site-p pc ell pos limit) (equal (len digits) 22) (equal (len held) 101)
    (ts-clearing-clock-pins-p pins prior) (ts-rc-aligned-p pc 0 ell pos limit read prior)
    (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
  (equal (ts-rad-value next (ts-row-replay pins prior)) (acl2::tp-value :isqrt (list (list :immediate rad))))))
 :hints (("Goal" :use (ts-rc-a-single-program-entry-establishes-all-square-root-controls
                ts-rad-each-complete-normalization-square-root-writes-the-reference-denominator)
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rc-a-reached-normalizer-produces-its-positive-model-denominator
 (let* ((pins (ts-rad-window-pins read hold issue digits terminal held store))
        (rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (word (ts-rad-value next (ts-row-replay pins prior))))
 (implies (and (ts-rc-site-p pc ell pos limit) (equal (len digits) 22) (equal (len held) 101)
    (ts-clearing-clock-pins-p pins prior) (ts-rc-aligned-p pc 0 ell pos limit read prior)
    (acl2::s14-a16-listp xs) (<= (len xs) 64) (equal (ts-rad-value read prior) rad))
  (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word))))
 :hints (("Goal" :use (ts-rc-a-single-program-entry-establishes-all-square-root-controls
                        ts-rad-the-fitted-square-root-supplies-the-positive-model-denominator)
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
