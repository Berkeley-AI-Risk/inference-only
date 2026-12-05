; Derive all 152 controller coordinates of each trained attention or feed-forward normalization row, including the divide iterations, from one entry and qualified clock contacts.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-input-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-midclock-domain (base row ell pos limit)
 (and (member-equal base '(6 63)) (unsigned-byte-p 6 row) (unsigned-byte-p 3 ell) (< ell 5)
      (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)))
(defun ts-midclock-length (phase) (if (equal phase 2) 128 8))
(defun ts-midclock-coordinate (base phase age row ell pos limit)
 (if (< age (ts-midclock-length phase)) (list 1 0 (+ base phase) age row 0 0 ell pos limit)
  (cond ((< phase 3) (list 1 0 (+ 1 base phase) 0 row 0 0 ell pos limit))
        ((< row 63) (list 1 0 base 0 (1+ row) 0 0 ell pos limit))
        (t (list 1 0 (+ 4 base) 0 0 0 0 ell pos limit)))))
(defun ts-midclock-step (base phase age row ell pos limit)
 (let ((s (ts-midclock-coordinate base phase age row ell pos limit)))
  (and (ts-body-canonical-active-p s)
       (equal (ts-body-next-coordinate s) (ts-midclock-coordinate base phase (1+ age) row ell pos limit)))))
(defmacro ts-midclock-check (base phase name)
 `(local (fgl::def-fgl-thm ,name
    (let ((age (loghead ,(if (equal phase 2) 7 3) age)) (row (loghead 6 row)) (ell (loghead 3 ell))
          (pos (loghead 7 pos)) (limit (loghead 7 limit)))
     (implies (ts-midclock-domain ,base row ell pos limit) (ts-midclock-step ,base ,phase age row ell pos limit))) :rule-classes nil)))
(ts-midclock-check 6 0 ts-midclock-site-6)
(ts-midclock-check 6 1 ts-midclock-site-7)
(ts-midclock-check 6 2 ts-midclock-site-8)
(ts-midclock-check 6 3 ts-midclock-site-9)
(ts-midclock-check 63 0 ts-midclock-site-63)
(ts-midclock-check 63 1 ts-midclock-site-64)
(ts-midclock-check 63 2 ts-midclock-site-65)
(ts-midclock-check 63 3 ts-midclock-site-66)

(defun ts-midclock-age-p (phase age)
 (and (member-equal phase '(0 1 2 3)) (if (equal phase 2) (unsigned-byte-p 7 age) (unsigned-byte-p 3 age))))
(defthmd ts-midclock-the-eight-layer-instructions-have-their-executable-controller-successor
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midclock-age-p phase age))
  (ts-midclock-step base phase age row ell pos limit))
 :hints (("Goal" :use (ts-midclock-site-6 ts-midclock-site-7 ts-midclock-site-8 ts-midclock-site-9 ts-midclock-site-63 ts-midclock-site-64 ts-midclock-site-65 ts-midclock-site-66)
      :in-theory (union-theories '(ts-midclock-domain ts-midclock-age-p member-equal acl2::loghead-identity
        car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-midclock-width-implies-before-end
 (implies (ts-midclock-age-p phase age) (< age (ts-midclock-length phase)))
 :hints (("Goal" :in-theory (enable ts-midclock-age-p ts-midclock-length unsigned-byte-p integer-range-p)))))
(local (defthmd ts-midclock-cursor-in-the-body
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midclock-age-p phase age))
    (< (nth 2 (ts-midclock-coordinate base phase age row ell pos limit)) 99))
 :hints (("Goal" :use ts-midclock-width-implies-before-end
    :in-theory (enable ts-midclock-domain ts-midclock-age-p ts-midclock-coordinate ts-midclock-length member-equal)))))
(defthmd ts-midclock-one-qualified-edge-advances-the-actual-controller-at-both-layer-normalizers
 (let* ((env (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p))))
  (implies (and (ts-midclock-domain base row ell pos limit) (ts-midclock-age-p phase age)
     (equal (ts-body-state env) (ts-midclock-coordinate base phase age row ell pos limit)) (ts-qn-bits-p p)
     (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
    (equal (ts-body-state next) (ts-midclock-coordinate base phase (1+ age) row ell pos limit))))
 :hints (("Goal" :use (ts-midclock-the-eight-layer-instructions-have-their-executable-controller-successor ts-midclock-cursor-in-the-body
        (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
        (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-qn-env p prior)))
        (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget
            (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-midclock-step ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-midclock-observed-p (base phase age row ell pos limit pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) t
  (and (equal (ts-body-state (ts-qn-env (car pins) prior)) (ts-midclock-coordinate base phase age row ell pos limit))
     (ts-midclock-observed-p base phase (1+ age) row ell pos limit (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-midclock-interval-age
 (implies (and (member-equal phase '(0 1 2 3)) (natp age) (natp stop) (<= stop (ts-midclock-length phase))
       (consp pins) (equal (+ age (len pins)) stop))
   (and (ts-midclock-age-p phase age) (natp (1+ age)) (equal (+ (1+ age) (len (cdr pins))) stop)))
 :hints (("Goal" :expand (len pins) :in-theory (enable ts-midclock-age-p ts-midclock-length unsigned-byte-p integer-range-p natp)
    :do-not-induct t))))
(local (defthm ts-midclock-empty-interval
 (implies (and (natp age) (not (consp pins)) (equal (+ age (len pins)) stop)) (equal age stop))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp) :do-not-induct t))))
(defthmd ts-midclock-every-qualified-gain-scale-divide-or-clip-instruction-follows-its-full-clock-sequence
 (implies (and (natp age) (natp stop) (member-equal phase '(0 1 2 3)) (<= stop (ts-midclock-length phase))
    (equal (+ age (len pins)) stop) (ts-midclock-domain base row ell pos limit)
    (equal (ts-body-state (ts-qn-env (car (append pins future)) prior)) (ts-midclock-coordinate base phase age row ell pos limit))
    (ts-run-contacts-p pins prior))
  (and (ts-midclock-observed-p base phase age row ell pos limit pins prior)
       (equal (ts-body-state (ts-qn-env (car future) (ts-row-replay pins prior))) (ts-midclock-coordinate base phase stop row ell pos limit))))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
     :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-run-contacts-p ts-row-replay ts-midclock-observed-p
        ts-qn-bits-p ts-qn-env binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/1" :use ts-midclock-empty-interval)
   ("Subgoal *1/2" :use (ts-midclock-interval-age
       (:instance ts-midclock-one-qualified-edge-advances-the-actual-controller-at-both-layer-normalizers
        (p (car pins)) (q (car (append (cdr pins) future)))))
      :do-not '(preprocess) :do-not-induct t)))

(defun ts-midslot-phase (i) (cond ((< i 8) 0) ((< i 16) 1) ((< i 144) 2) (t 3)))
(defun ts-midslot-age (i) (cond ((< i 8) i) ((< i 16) (- i 8)) ((< i 144) (- i 16)) (t (- i 144))))
(defun ts-midslot-coordinate (base i row ell pos limit)
 (ts-midclock-coordinate base (ts-midslot-phase i) (ts-midslot-age i) row ell pos limit))
(defun ts-midslot-valid-p (i) (and (unsigned-byte-p 8 i) (< i 152)))
(defun ts-midslot-next-p (base i row ell pos limit)
 (and (ts-midclock-age-p (ts-midslot-phase i) (ts-midslot-age i))
    (equal (ts-midclock-coordinate base (ts-midslot-phase i) (1+ (ts-midslot-age i)) row ell pos limit)
           (ts-midslot-coordinate base (1+ i) row ell pos limit))))
(local (fgl::def-fgl-thm ts-midslot-binary-next
 (let ((i (loghead 8 i)) (b (if base 6 63)) (row (loghead 6 row)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (< i 152) (ts-midslot-next-p b i row ell pos limit))) :rule-classes nil))
(local (defthmd ts-midslot-next
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i))
    (ts-midslot-next-p base i row ell pos limit))
 :hints (("Goal" :use ((:instance ts-midslot-binary-next (base (equal base 6))))
    :in-theory (union-theories '(ts-midclock-domain ts-midslot-valid-p acl2::loghead-identity member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-midslot-aligned-p (base i row ell pos limit env)
 (and (equal (ts-body-state env) (ts-midslot-coordinate base i row ell pos limit))
      (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)))
(defthmd ts-midslot-a-qualified-clock-advances-the-whole-row-and-both-arithmetic-engines
 (let ((env (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p))))
  (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
    (ts-midslot-aligned-p base i row ell pos limit env) (ts-qn-bits-p p)
    (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
    (ts-midslot-aligned-p base (1+ i) row ell pos limit next)))
 :hints (("Goal" :use (ts-midslot-next
    (:instance ts-midclock-one-qualified-edge-advances-the-actual-controller-at-both-layer-normalizers
       (phase (ts-midslot-phase i)) (age (ts-midslot-age i)))
    (:instance ts-midclock-the-eight-layer-instructions-have-their-executable-controller-successor
       (phase (ts-midslot-phase i)) (age (ts-midslot-age i)))
    (:instance ts-midclock-cursor-in-the-body (phase (ts-midslot-phase i)) (age (ts-midslot-age i)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil)
      (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t)
      (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-midslot-aligned-p ts-midslot-next-p ts-midclock-step ts-midslot-coordinate ts-qn-env ts-qn-bits-p
         ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-midslot-contacts-p (n pins prior)
 (if (zp n) t (let* ((i (1- n)) (env (ts-mp-env-at i pins prior)))
   (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) env) 0)
        (ts-engine-ready-p env) (ts-midslot-contacts-p i pins prior)))))
(local (defun ts-midslot-count (n) (if (zp n) 0 (1+ (ts-midslot-count (1- n))))))
(local (defthmd ts-midslot-ordered-index
 (implies (and (posp n) (<= n 152))
  (and (natp (1- n)) (ts-midslot-valid-p (1- n)) (equal (1+ (1- n)) n) (<= (1- n) 152)))
 :hints (("Goal" :in-theory (enable ts-midslot-valid-p unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-midslot-later-clock
 (implies (posp n)
   (equal (ts-qn-env (nth n pins) (ts-row-state-after (ts-mp-state-at (1- n) pins prior) (nth (1- n) pins)))
          (ts-mp-env-at n pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior))
   :in-theory (union-theories '(ts-mp-env-at posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midslot-the-entry-determines-the-controller-and-engines-through-every-clock-of-a-layer-normalization-row
 (implies (and (natp n) (<= n 152) (ts-midclock-domain base row ell pos limit) (ts-midslot-contacts-p n pins prior)
       (ts-midslot-aligned-p base 0 row ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-midslot-aligned-p base n row ell pos limit (ts-mp-env-at n pins prior)))
 :hints (("Goal" :induct (ts-midslot-count n) :in-theory (union-theories '((:induction ts-midslot-count) ts-midslot-contacts-p natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-midslot-ordered-index
     (:instance ts-midslot-a-qualified-clock-advances-the-whole-row-and-both-arithmetic-engines (i (1- n))
            (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :in-theory (union-theories '(ts-midslot-contacts-p ts-midslot-later-clock ts-mp-env-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-midslot-suffix
 (implies (and (natp i) (natp n) (<= i n) (ts-midslot-contacts-p n pins prior))
   (ts-midslot-contacts-p i pins prior))
 :hints (("Goal" :induct (ts-midslot-count n) :in-theory (union-theories '((:induction ts-midslot-count) ts-midslot-contacts-p natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal i n)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midslot-contact-at
 (implies (and (natp i) (< i 152) (ts-midslot-contacts-p 152 pins prior))
  (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)
      (ts-engine-ready-p (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-midslot-suffix (n 152) (i (1+ i))))
      :expand ((ts-midslot-contacts-p (1+ i) pins prior))
      :in-theory (e/d (posp natp zp) (ts-midslot-contacts-p ts-mp-env-at ts-qn-bits-p ts-engine-ready-p ts-control-cancel-form svex-eval nth))
      :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midslot-observation-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
   (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
   (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env)) (equal (nth 4 s) (svex-eval (ts-launch-observe :row) env))
   (equal (nth 7 s) (svex-eval (ts-launch-observe :layer) env)) (equal (nth 8 s) (svex-eval (ts-launch-observe :position) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                 (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-midslot-physical-fields
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
     (ts-midslot-aligned-p base i row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p (+ base (ts-midslot-phase i)) (ts-midslot-age i) env)
     (equal (svex-eval (ts-gain-row) env) row) (equal (svex-eval (ts-launch-observe :layer) env) ell)
     (equal (svex-eval (ts-launch-observe :position) env) pos)))
 :hints (("Goal" :use (ts-midslot-observation-fields ts-midslot-next
     (:instance ts-midclock-width-implies-before-end (phase (ts-midslot-phase i)) (age (ts-midslot-age i))))
   :in-theory (union-theories '(ts-midslot-aligned-p ts-midslot-next-p ts-midslot-coordinate ts-midclock-coordinate ts-factor-clock-p
        ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-midslot-entry-p (base row ell pos limit pins prior)
 (and (ts-midclock-domain base row ell pos limit) (ts-midslot-aligned-p base 0 row ell pos limit (ts-mp-env-at 0 pins prior))))
(defthmd ts-midslot-every-fitted-clock-reports-its-exact-row-layer-phase-and-age
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior) (ts-midslot-valid-p i))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (+ base (ts-midslot-phase i)) (ts-midslot-age i) env)
     (ts-engine-ready-p env) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
     (equal (svex-eval (ts-gain-row) env) row) (equal (svex-eval (ts-launch-observe :layer) env) ell)
     (equal (svex-eval (ts-launch-observe :position) env) pos))))
 :hints (("Goal" :use (ts-midslot-contact-at (:instance ts-midslot-suffix (n 152))
     (:instance ts-midslot-physical-fields (env (ts-mp-env-at i pins prior)))
     (:instance ts-midslot-the-entry-determines-the-controller-and-engines-through-every-clock-of-a-layer-normalization-row (n i)))
   :in-theory (union-theories '(ts-midslot-entry-p ts-midslot-valid-p ts-midslot-aligned-p unsigned-byte-p integer-range-p natp
          (:e expt) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (fgl::def-fgl-thm ts-midslot-div-op-8 (equal (car (s14-progress-decode 8 pos)) 9) :rule-classes nil))
(local (fgl::def-fgl-thm ts-midslot-div-op-65 (equal (car (s14-progress-decode 65 pos)) 9) :rule-classes nil))
(local (defthmd ts-midslot-during-div
 (implies (and (member-equal pc '(8 65)) (ts-factor-clock-p pc age env))
  (and (equal (ts-engine-op env) 9) (ts-iter-model-active-p nil (ts-body-state env))))
 :hints (("Goal" :use (ts-engine-op-is-the-program-opcode ts-midslot-observation-fields
       (:instance ts-midslot-div-op-8 (pos (nth 8 (ts-body-state env)))) (:instance ts-midslot-div-op-65 (pos (nth 8 (ts-body-state env)))))
    :in-theory (union-theories '(ts-factor-clock-p ts-iter-model-active-p member-equal car-cons cdr-cons
         (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthm ts-midslot-div-age
 (implies (unsigned-byte-p 7 age)
   (and (implies (equal age 66) (equal (- age 3) 63))
     (implies (and (< 2 age) (<= age 66)) (and (not (< (- age 3) 0)) (< (- age 3) 64)))
     (implies (< 66 age) (not (< (- age 3) 64)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-midslot-div-controls
 (implies (and (member-equal pc '(8 65)) (unsigned-byte-p 7 age) (ts-factor-clock-p pc age env)
        (ts-iter-agrees-p nil env) (ts-engine-ready-p env))
  (and (implies (equal age 2) (ts-middiv-clock-p pc nil env))
       (implies (and (< 2 age) (<= age 66)) (ts-qn-running-p env))
       (implies (equal age 66) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63))
       (implies (and (< 66 age) (< age 127)) (ts-qn-hold-p env))
       (implies (equal age 127) (ts-middiv-clock-p pc t env))))
 :hints (("Goal" :use (ts-midslot-during-div ts-midslot-div-age ts-midslot-observation-fields
      (:instance (:definition ts-factor-clock-p)))
    :in-theory (union-theories '(ts-middiv-clock-p ts-qn-running-p ts-qn-hold-p
      ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-engine-ready-p
      ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag member-equal car-cons cdr-cons
      (:e member-equal) (:e consp) (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-midslot-div-offset
 (implies (and (natp i) (<= 18 i) (< i 144))
   (and (unsigned-byte-p 7 (- i 16)) (equal (ts-midslot-phase i) 2) (equal (ts-midslot-age i) (- i 16)) (ts-midslot-valid-p i)
      (iff (equal (- i 16) 2) (equal i 18)) (iff (equal (- i 16) 66) (equal i 82))
      (iff (equal (- i 16) 127) (equal i 143)) (iff (< 2 (- i 16)) (< 18 i))
      (iff (<= (- i 16) 66) (<= i 82)) (iff (< 66 (- i 16)) (< 82 i)) (iff (< (- i 16) 127) (< i 143))))
 :rule-classes nil :hints (("Goal" :in-theory (enable ts-midslot-phase ts-midslot-age ts-midslot-valid-p natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-midslot-div-sites
 (implies (ts-midclock-domain base row ell pos limit) (member-equal (+ 2 base) '(8 65)))
 :hints (("Goal" :in-theory (enable ts-midclock-domain member-equal)))))
(defthmd ts-midslot-the-row-schedule-launches-exactly-64-divider-digits-and-retires-the-quotient
 (let ((env (ts-mp-env-at i pins prior)) (pc (+ 2 base)))
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
          (natp i) (<= 18 i) (< i 144))
   (and (ts-qn-bits-p (nth i pins))
      (implies (equal i 18) (ts-middiv-clock-p pc nil env)) (implies (and (< 18 i) (<= i 82)) (ts-qn-running-p env))
      (implies (equal i 82) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63))
      (implies (and (< 82 i) (< i 143)) (ts-qn-hold-p env))
      (implies (equal i 143) (ts-middiv-clock-p pc t env)))))
 :hints (("Goal" :use (ts-midslot-every-fitted-clock-reports-its-exact-row-layer-phase-and-age ts-midslot-div-sites ts-midslot-div-offset
      (:instance ts-midslot-div-controls (pc (+ 2 base)) (age (- i 16)) (env (ts-mp-env-at i pins prior))))
   :in-theory (union-theories '(ts-midslot-entry-p commutativity-of-+) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
