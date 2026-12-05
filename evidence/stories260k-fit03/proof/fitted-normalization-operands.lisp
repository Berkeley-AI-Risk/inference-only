; Trace all final normalization columns from issued operands to the physical scoring frame.
(in-package "SV")
(include-book "fitted-division-window"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Keep the fitted program cursor and divider state aligned with the row clock.
(defun ts-nw-row-clock-p (slot env)
 (cond ((equal slot 18) (ts-qn-request-p env))
       ((equal slot 82) (and (ts-qn-running-p env) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)))
       ((and (< 18 slot) (< slot 82)) (ts-qn-running-p env))
       ((and (< 82 slot) (< slot 143)) (ts-qn-hold-p env))
       ((equal slot 143) (ts-qn-retire-p env)) (t t)))
(defun ts-nw-aligned-p (slot row pos pin prior)
 (let ((env (ts-qn-env pin prior)))
   (and (equal (ts-body-state env) (ts-frame-stop-state slot row pos)) (ts-iter-agrees-p nil env))))
(local (defthmd ts-nw-a-normalization-slot-is-in-the-program
 (and (< (nth 2 (ts-frame-coordinate slot row pos)) 99)
      (implies (and (<= 16 slot) (< slot 144))
         (and (equal (nth 0 (ts-frame-coordinate slot row pos)) 1)
              (equal (nth 1 (ts-frame-coordinate slot row pos)) 0)
              (equal (nth 2 (ts-frame-coordinate slot row pos)) 96)
              (equal (nth 3 (ts-frame-coordinate slot row pos)) (- slot 16)))))
 :hints (("Goal" :in-theory (union-theories '(ts-frame-coordinate ts-norm-cursor nth
           (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e equal)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-nw-one-real-clock-advances-the-row-and-divider-together
 (let ((env (ts-qn-env pin prior)) (after (ts-row-state-after prior pin)))
  (implies (and (ts-frame-slot-p slot) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
                (ts-nw-aligned-p slot row pos pin prior) (ts-qn-bits-p pin)
                (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
    (ts-nw-aligned-p (1+ slot) row pos future after)))
 :hints (("Goal" :use (ts-nw-a-normalization-slot-is-in-the-program ts-frame-one-step-for-every-instruction-and-age
    (:instance ts-frame-the-real-clock-advances-the-row-and-preserves-the-frame-before-saturation (rst (car pin)) (rx (cadr pin))
                       (next-rst (car future)) (next-rx (cadr future)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car pin)) (rx (cadr pin))
                       (next-rst (car future)) (next-rx (cadr future))))
  :in-theory (union-theories '(ts-nw-aligned-p ts-qn-env ts-qn-bits-p ts-frame-stop-state ts-frame-slot-p
       ts-frame-one-sized-step ts-row-state-after car-cons cdr-cons unsigned-byte-p integer-range-p (:e expt) (:e booleanp)
       (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (fgl::def-fgl-thm ts-nw-sized-division-opcode
 (equal (car (s14-progress-decode 96 (loghead 7 pos))) 9) :rule-classes nil))
(local (defthmd ts-nw-the-division-opcode-is-independent-of-position
 (implies (unsigned-byte-p 7 pos) (equal (car (s14-progress-decode 96 pos)) 9))
 :hints (("Goal" :use (ts-nw-sized-division-opcode)
       :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-nw-the-row-coordinate-carries-the-position
 (equal (nth 8 (ts-frame-coordinate slot row pos)) pos)
 :hints (("Goal" :in-theory (union-theories '(ts-frame-coordinate ts-norm-cursor nth
           (:e <) car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-nw-the-four-physical-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-nw-the-physical-state-at-a-division-age
 (implies (and (unsigned-byte-p 7 pos) (natp slot) (<= 16 slot) (< slot 144)
               (equal (ts-body-state env) (ts-frame-coordinate slot row pos)))
    (and (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
         (equal (svex-eval (ts-launch-observe :pc) env) 96) (equal (svex-eval (ts-launch-observe :age) env) (- slot 16))
         (equal (ts-engine-op env) 9) (ts-iter-model-active-p nil (ts-body-state env))))
 :hints (("Goal" :use (ts-nw-a-normalization-slot-is-in-the-program ts-nw-the-four-physical-cursor-fields
           ts-engine-op-is-the-program-opcode)
   :in-theory (union-theories '(ts-iter-model-active-p ts-nw-the-row-coordinate-carries-the-position ts-nw-the-division-opcode-is-independent-of-position (:e equal))
                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

; Map the instruction age to issue, digit, hold, and retirement.
(local (defthmd ts-nw-division-region-numeric-ages
 (implies (and (natp slot) (<= 16 slot) (< slot 144))
  (let ((age (- slot 16)))
   (and (unsigned-byte-p 7 age) (equal (equal age 2) (equal slot 18))
        (equal (equal age 127) (equal slot 143)) (equal (equal (- age 3) 63) (equal slot 82))
        (equal (< 2 age) (< 18 slot)) (equal (< (- age 3) 64) (< slot 83))
        (equal (< 66 age) (< 82 slot)) (equal (< age 127) (< slot 143)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))))
(local (defthm ts-nw-no-integer-between-the-last-digit-and-hold
 (implies (and (natp slot) (< 82 slot)) (not (< slot 83)))
 :rule-classes nil :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-nw-aged-division-has-the-required-physical-control-values
 (implies (and (unsigned-byte-p 7 pos) (natp slot) (<= 16 slot) (< slot 144)
           (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env)
           (ts-iter-agrees-p nil env) (equal (ts-body-state env) (ts-frame-coordinate slot row pos)))
    (ts-nw-row-clock-p slot env))
 :hints (("Goal" :use (ts-nw-the-physical-state-at-a-division-age ts-nw-division-region-numeric-ages ts-nw-no-integer-between-the-last-digit-and-hold
          ts-nw-the-four-physical-cursor-fields)
    :in-theory (union-theories '(ts-nw-row-clock-p ts-qn-request-p ts-qn-running-p ts-qn-hold-p ts-qn-retire-p
        ts-qn-ordinary-clock-p ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status
        ts-slow-state ts-engine-ready-p ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag
        car-cons cdr-cons (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-nw-the-reached-row-supplies-the-divider-controls-for-this-clock
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-frame-slot-p slot) (unsigned-byte-p 7 pos) (ts-nw-aligned-p slot row pos pin prior)
               (equal (svex-eval (ts-control-cancel-form) env) 0) (ts-engine-ready-p env))
          (ts-nw-row-clock-p slot env)))
 :hints (("Goal" :use ((:instance ts-nw-aged-division-has-the-required-physical-control-values (env (ts-qn-env pin prior))))
     :cases ((and (<= 16 slot) (< slot 144)))
     :in-theory (union-theories '(ts-nw-aligned-p ts-frame-slot-p ts-frame-stop-state ts-nw-row-clock-p
       unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))

; Advance the alignment through the row using the actual pin history.
(defun ts-nw-pin-history-p (slot pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) t
  (and (ts-qn-bits-p (car pins)) (ts-nw-row-clock-p slot (ts-qn-env (car pins) prior))
       (ts-nw-pin-history-p (1+ slot) (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-nw-nonempty-window-has-a-valid-slot
 (implies (and (natp slot) (natp stop) (<= stop 152) (consp pins) (equal (+ slot (len pins)) stop))
     (and (ts-frame-slot-p slot) (natp (1+ slot)) (equal (+ (1+ slot) (len (cdr pins))) stop)))
 :hints (("Goal" :expand (len pins) :in-theory (enable ts-frame-slot-p unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(local (defthm ts-nw-empty-row-interval-reaches-its-end
 (implies (and (natp slot) (not (consp pins)) (equal (+ slot (len pins)) stop)) (equal slot stop))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp) :do-not-induct t))))
(defthmd ts-nw-the-reached-engine-supplies-the-entire-row-clock-history
 (implies (and (natp slot) (natp stop) (<= stop 152) (equal (+ slot (len pins)) stop)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p pins prior)
               (ts-nw-aligned-p slot row pos (car (append pins future)) prior))
      (and (ts-nw-pin-history-p slot pins prior)
           (ts-nw-aligned-p stop row pos (car future) (ts-row-replay pins prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-run-contacts-p ts-nw-pin-history-p
          ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/1" :use (ts-nw-empty-row-interval-reaches-its-end))
   ("Subgoal *1/2" :use (ts-nw-nonempty-window-has-a-valid-slot
      (:instance ts-nw-one-real-clock-advances-the-row-and-divider-together
           (pin (car pins)) (future (car (append (cdr pins) future))))
      (:instance ts-nw-the-reached-row-supplies-the-divider-controls-for-this-clock (pin (car pins))))
    :in-theory (union-theories '(ts-qn-bits-p ts-qn-env ts-row-replay ts-nw-pin-history-p ts-run-contacts-p binary-append endp
          car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; Derive the complete numerical division window from that alignment.
(local (defthm ts-nw-successor-plus-tail-length
 (implies (and (natp slot) (consp pins)) (and (natp (1+ slot)) (equal (+ (1+ slot) (len (cdr pins))) (+ slot (len pins)))))
 :rule-classes nil :hints (("Goal" :expand (len pins) :in-theory (enable natp)))))
(local (defthm ts-nw-empty-prefix-leaves-the-slot
 (implies (and (natp slot) (not (consp pins))) (equal (+ slot (len pins)) slot))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp)))))
(defthmd ts-nw-split-clock-history-at-a-prefix
 (implies (natp slot)
   (equal (ts-nw-pin-history-p slot (append pins tail) prior)
      (and (ts-nw-pin-history-p slot pins prior)
           (ts-nw-pin-history-p (+ slot (len pins)) tail (ts-row-replay pins prior)))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-row-replay ts-nw-pin-history-p binary-append endp
                car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use (ts-nw-empty-prefix-leaves-the-slot))
    ("Subgoal *1/2" :use (ts-nw-successor-plus-tail-length) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-nw-digit-and-wait-interval-bounds
 (implies (and (natp slot) (consp pins))
   (and (implies (and (<= 19 slot) (<= (+ slot (len pins)) 82))
           (and (< 18 slot) (< slot 82) (not (equal slot 18)) (not (equal slot 82)) (<= 19 (1+ slot))))
        (implies (and (<= 83 slot) (<= (+ slot (len pins)) 143))
           (and (< 82 slot) (< slot 143) (< 18 slot) (not (equal slot 82)) (<= 83 (1+ slot))))))
 :hints (("Goal" :expand (len pins) :in-theory (enable natp) :do-not-induct t))))
(defthmd ts-nw-the-running-and-hold-subwindows-have-the-required-controls
 (implies (and (natp slot) (ts-nw-pin-history-p slot pins prior))
  (and (implies (and (<= 19 slot) (<= (+ slot (len pins)) 82)) (ts-qn-running-pins-p pins prior))
       (implies (and (<= 83 slot) (<= (+ slot (len pins)) 143)) (ts-qn-held-pins-p pins prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
        :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-nw-pin-history-p ts-qn-running-pins-p
             ts-qn-held-pins-p ts-qn-bits-p ts-qn-env endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
             (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-nw-successor-plus-tail-length ts-nw-digit-and-wait-interval-bounds)
        :in-theory (union-theories '(ts-nw-pin-history-p ts-qn-running-pins-p ts-qn-held-pins-p ts-nw-row-clock-p
             ts-qn-bits-p ts-qn-env endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-nw-the-126-clocks-of-division-satisfy-the-complete-window
 (implies (and (equal (len digits) 63) (equal (len held) 60)
               (ts-nw-pin-history-p 18 (ts-qn-window-pins issue digits terminal held store) prior))
          (ts-qn-window-p issue digits terminal held store prior))
 :hints (("Goal" :use (
   (:instance ts-nw-the-running-and-hold-subwindows-have-the-required-controls (slot 19)
         (pins digits) (prior (ts-row-state-after prior issue)))
   (:instance ts-nw-the-running-and-hold-subwindows-have-the-required-controls (slot 83)
         (pins held) (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   :expand ((:free (n a b st) (ts-nw-pin-history-p n (cons a b) st)) (:free (n st) (ts-nw-pin-history-p n nil st)))
   :in-theory (union-theories '(ts-nw-split-clock-history-at-a-prefix ts-qn-window-pins ts-qn-window-p ts-nw-row-clock-p ts-qn-env
            endp car-cons cdr-cons (:e endp) (:e consp) (:e <) (:e natp) (:e binary-+) (:e car) (:e cdr) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Follow one rounded quotient into the activation memory.
(defun ts-nw-window (parts)
 (ts-qn-window-pins (nth 1 parts) (nth 2 parts) (nth 3 parts) (nth 4 parts) (nth 5 parts)))
(defun ts-nw-prep (parts) (append (car parts) (ts-nw-window parts)))
(defun ts-nw-layout-p (parts)
 (and (equal (len (car parts)) 18) (equal (len (nth 2 parts)) 63) (equal (len (nth 4 parts)) 60)))
(defun ts-nw-issue-env (parts prior) (ts-qn-env (nth 1 parts) (ts-row-replay (car parts) prior)))
(defun ts-nw-numerator (parts prior) (svex-eval (ts-div-source :a) (ts-nw-issue-env parts prior)))
(defun ts-nw-denominator (parts prior) (svex-eval (ts-div-source :den) (ts-nw-issue-env parts prior)))
(defun ts-nw-operands-p (parts prior)
 (and (unsigned-byte-p 64 (ts-nw-numerator parts prior)) (unsigned-byte-p 47 (ts-nw-denominator parts prior))
      (posp (ts-nw-denominator parts prior))))
(defun ts-nw-reference-division (parts prior)
 (acl2::tp-value :div (list (list :immediate (logext 64 (ts-nw-numerator parts prior))) (list :immediate (ts-nw-denominator parts prior)))))
(defun ts-nw-reference-activation (parts prior)
 (loghead 16 (acl2::tp-value :sat (list (list :a (ts-nw-reference-division parts prior))))))
(local (defthmd ts-nw-count-appended-clocks
 (equal (len (append a b)) (+ (len a) (len b)))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append len)))))
(defthmd ts-nw-the-normalization-preparation-uses-144-clocks
 (implies (ts-nw-layout-p parts) (equal (len (ts-nw-prep parts)) 144))
 :hints (("Goal" :in-theory (union-theories '(ts-nw-layout-p ts-nw-prep ts-nw-window ts-qn-window-pins ts-nw-count-appended-clocks
           (:e binary-+) (:e consp) (:e endp) (:e equal) car-cons cdr-cons (:e len))
        (theory 'minimal-theory))
   :expand ((:free (a b) (len (cons a b)))) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-nw-nonempty-preparation-selects-the-same-first-sample
 (implies (ts-nw-layout-p parts) (equal (car (append (ts-nw-prep parts) future)) (car (ts-nw-prep parts))))
 :hints (("Goal" :cases ((consp (ts-nw-prep parts))) :use (ts-nw-the-normalization-preparation-uses-144-clocks)
   :expand ((len (ts-nw-prep parts))) :in-theory (union-theories '(binary-append endp car-cons (:e equal))
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-nw-a-single-aligning-state-derives-the-entire-division-window
 (let ((prep (ts-nw-prep parts)))
 (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p prep prior)
               (ts-nw-aligned-p 0 row pos (car prep) prior))
    (ts-qn-window-p (nth 1 parts) (nth 2 parts) (nth 3 parts) (nth 4 parts) (nth 5 parts) (ts-row-replay (car parts) prior))))
 :hints (("Goal" :use (ts-nw-the-normalization-preparation-uses-144-clocks
       (:instance ts-nw-the-reached-engine-supplies-the-entire-row-clock-history (slot 0) (stop 144)
                         (pins (ts-nw-prep parts)) (future nil))
       (:instance ts-nw-split-clock-history-at-a-prefix (slot 0) (pins (car parts)) (tail (ts-nw-window parts)))
       (:instance ts-nw-the-126-clocks-of-division-satisfy-the-complete-window (issue (nth 1 parts)) (digits (nth 2 parts))
                    (terminal (nth 3 parts)) (held (nth 4 parts)) (store (nth 5 parts)) (prior (ts-row-replay (car parts) prior)))
       (:instance ts-nw-nonempty-preparation-selects-the-same-first-sample (future nil)))
     :in-theory (union-theories '(ts-nw-layout-p ts-nw-prep ts-nw-window (:e binary-+) (:e natp) (:e <) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-nw-replay-window-after-a-prefix
 (equal (ts-row-replay (append a b) prior) (ts-row-replay b (ts-row-replay a prior)))
 :hints (("Goal" :induct (ts-row-replay a prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay binary-append endp car-cons cdr-cons
                  (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-nw-the-saturation-scalar-comes-from-the-independent-division
 (let* ((prep (ts-nw-prep parts)) (word (ts-frame-saturation-input clip prep prior)))
 (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p prep prior)
               (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-nw-operands-p parts prior))
       (and (unsigned-byte-p 64 word) (equal (logext 64 word) (ts-nw-reference-division parts prior)))))
 :hints (("Goal" :use (ts-nw-a-single-aligning-state-derives-the-entire-division-window
        (:instance ts-qn-the-contiguous-fitted-pin-history-writes-the-reference-division (issue (nth 1 parts)) (digits (nth 2 parts))
          (terminal (nth 3 parts)) (held (nth 4 parts)) (store (nth 5 parts)) (prior (ts-row-replay (car parts) prior)) (future (car clip))))
      :in-theory (union-theories '(ts-frame-saturation-input ts-nw-operands-p ts-nw-reference-division ts-nw-numerator
           ts-nw-denominator ts-nw-issue-env ts-qn-env ts-nw-prep ts-nw-window ts-nw-replay-window-after-a-prefix)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-nw-row-p (parts clip prior)
 (let ((prep (ts-nw-prep parts)))
   (and (ts-nw-layout-p parts) (equal (len clip) 8) (ts-nw-operands-p parts prior)
        (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior)))))
(defthmd ts-nw-the-reached-row-writes-the-rounded-and-clipped-activation
 (let* ((prep (ts-nw-prep parts)) (after (ts-frame-next-row clip prep prior)))
  (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
                (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-nw-row-p parts clip prior))
    (and (equal (ts-body-current future after) (ts-frame-after-row row pos))
         (equal (ts-head-activation-column-word probe after)
                (if (equal probe row) (ts-nw-reference-activation parts prior) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use (ts-nw-the-normalization-preparation-uses-144-clocks ts-nw-the-saturation-scalar-comes-from-the-independent-division
        (:instance ts-frame-a-complete-row-stores-its-saturated-quotient-and-advances (prep (ts-nw-prep parts)) (last-eight clip)))
     :in-theory (union-theories '(ts-nw-aligned-p ts-qn-env ts-body-current ts-frame-stop-state ts-nw-row-p ts-frame-valid-row-p
        ts-nw-reference-activation ts-frame-row-result ts-norm-reference-word (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Carry the state into the next column.
(local (defthmd ts-nw-contacts-on-two-adjacent-pin-windows
 (equal (ts-run-contacts-p (append a b) prior)
     (and (ts-run-contacts-p a prior) (ts-run-contacts-p b (ts-row-replay a prior))))
 :hints (("Goal" :induct (ts-row-replay a prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-run-contacts-p ts-row-replay binary-append endp
        car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-nw-a-preparation-actually-has-a-first-clock
 (implies (ts-nw-layout-p parts) (consp (ts-nw-prep parts)))
 :hints (("Goal" :cases ((consp (ts-nw-prep parts))) :use (ts-nw-the-normalization-preparation-uses-144-clocks)
   :expand ((len (ts-nw-prep parts))) :in-theory (union-theories '(endp (:e equal))
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-nw-append-preserves-the-first-clock
 (implies (consp a) (and (consp (append a b)) (equal (car (append a b)) (car a))))
 :hints (("Goal" :expand (append a b) :in-theory (union-theories '(endp car-cons (:e consp)) (theory 'minimal-theory))))))
(defthmd ts-nw-the-whole-normalization-row-preserves-next-instruction-alignment
 (let ((prep (ts-nw-prep parts)))
  (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-nw-row-p parts clip prior)
                (ts-nw-aligned-p 0 row pos (car prep) prior))
   (ts-nw-aligned-p 152 row pos future (ts-frame-next-row clip prep prior))))
 :hints (("Goal" :use (ts-nw-the-normalization-preparation-uses-144-clocks
       ts-nw-a-preparation-actually-has-a-first-clock
       (:instance ts-nw-the-reached-engine-supplies-the-entire-row-clock-history
                (slot 0) (stop 152) (pins (append (ts-nw-prep parts) clip)) (future (list future))))
   :in-theory (union-theories '(ts-nw-row-p ts-nw-append-preserves-the-first-clock ts-nw-contacts-on-two-adjacent-pin-windows ts-nw-replay-window-after-a-prefix
               ts-frame-next-row ts-nw-count-appended-clocks endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e binary-+) (:e <) (:e natp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-nw-sections (rows)
 (if (endp rows) nil
     (cons (list (ts-nw-prep (caar rows)) (cadar rows)) (ts-nw-sections (cdr rows)))))
(defun ts-nw-next (record prior) (ts-frame-next-row (cadr record) (ts-nw-prep (car record)) prior))
(defun ts-nw-rows-p (rows prior)
 (if (endp rows) t
    (and (ts-nw-row-p (caar rows) (cadar rows) prior) (ts-nw-rows-p (cdr rows) (ts-nw-next (car rows) prior)))))
(defun ts-nw-column-activation (col row rows prior)
 (declare (xargs :measure (len rows)))
 (if (endp rows) (ts-norm-reference-word 0)
   (if (equal col row) (ts-nw-reference-activation (caar rows) prior)
     (ts-nw-column-activation col (1+ row) (cdr rows) (ts-nw-next (car rows) prior)))))
(defun ts-nw-rows-induct (row rows prior)
 (declare (xargs :measure (len rows)))
 (if (endp rows) (list row prior) (ts-nw-rows-induct (1+ row) (cdr rows) (ts-nw-next (car rows) prior))))

; Supply the activation and the row hypotheses for every column.
(local (defthm ts-nw-remaining-shape
 (implies (and (natp row) (consp rows) (equal (+ row (len rows)) 64))
  (and (unsigned-byte-p 6 row) (natp (1+ row)) (equal (+ (1+ row) (len (cdr rows))) 64)
       (implies (consp (cdr rows)) (< row 63))))
 :rule-classes nil
 :hints (("Goal" :cases ((consp (cdr rows))) :expand ((len rows) (len (cdr rows)))
          :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))))
(local (defthmd ts-nw-the-first-row-qualifies-the-projected-sections
 (let* ((record (car rows)) (parts (car record)) (clip (cadr record)) (prep (ts-nw-prep parts))
        (after (ts-nw-next record prior)) (following (car (ts-nw-prep (caar (cdr rows))))))
  (implies (and (consp rows) (natp row) (equal (+ row (len rows)) 64) (unsigned-byte-p 7 pos)
                (ts-nw-rows-p rows prior) (ts-nw-aligned-p 0 row pos (car prep) prior))
   (and (ts-frame-valid-row-p prep clip prior) (ts-nw-rows-p (cdr rows) after)
        (equal (ts-norm-reference-word (ts-frame-saturation-input clip prep prior)) (ts-nw-reference-activation parts prior))
        (implies (consp (cdr rows)) (ts-nw-aligned-p 0 (1+ row) pos following after)))))
 :hints (("Goal" :use (ts-nw-remaining-shape
   (:instance ts-nw-the-saturation-scalar-comes-from-the-independent-division (parts (caar rows)) (clip (cadar rows)))
   (:instance ts-nw-the-normalization-preparation-uses-144-clocks (parts (caar rows)))
   (:instance ts-nw-the-whole-normalization-row-preserves-next-instruction-alignment
      (parts (caar rows)) (clip (cadar rows)) (future (car (ts-nw-prep (caar (cdr rows)))))))
   :expand ((ts-nw-rows-p rows prior))
   :in-theory (union-theories '(ts-nw-row-p ts-nw-next ts-nw-aligned-p ts-frame-stop-state ts-frame-after-row
       ts-nw-reference-activation ts-norm-reference-word ts-frame-valid-row-p endp
       car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-nw-each-division-supplies-its-column-and-the-whole-frame-is-qualified
 (let ((sections (ts-nw-sections rows)))
  (implies (and (natp row) (equal (+ row (len rows)) 64) (unsigned-byte-p 7 pos) (ts-nw-rows-p rows prior)
          (implies (consp rows) (ts-nw-aligned-p 0 row pos (car (ts-nw-prep (caar rows))) prior)))
    (and (ts-frame-rows-p sections prior)
         (equal (ts-norm-reference-word (ts-frame-quotient-for-column col row sections prior))
                (ts-nw-column-activation col row rows prior)))))
 :hints (("Goal" :induct (ts-nw-rows-induct row rows prior)
    :expand ((ts-nw-sections rows) (:free (pr) (ts-frame-rows-p (cons (list (ts-nw-prep (caar rows)) (cadar rows))
                (ts-nw-sections (cdr rows))) pr))
             (:free (c r pr) (ts-frame-quotient-for-column c r (cons (list (ts-nw-prep (caar rows)) (cadar rows))
                (ts-nw-sections (cdr rows))) pr))
             (ts-nw-column-activation col row rows prior))
    :in-theory (union-theories '((:induction ts-nw-rows-induct) ts-nw-next endp
      (:e endp) (:e consp) (:e equal) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-nw-remaining-shape ts-nw-the-first-row-qualifies-the-projected-sections)
       :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-nw-sections rows) (ts-nw-column-activation col row rows prior)
                   (ts-frame-rows-p nil prior) (ts-frame-quotient-for-column col row nil prior))
        :in-theory (union-theories '(endp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))

; Connect the 64 computed words to the trained vocabulary input.
(local (defthmd ts-nw-projection-retains-the-number-of-rows
 (equal (len (ts-nw-sections rows)) (len rows))
 :hints (("Goal" :induct (len rows) :in-theory (union-theories '(len (:induction len) ts-nw-sections endp
     car-cons cdr-cons (:e len) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-nw-first-preparation-in-a-sixty-four-row-frame
 (implies (equal (len rows) 64)
   (and (consp rows) (equal (caar (ts-nw-sections rows)) (ts-nw-prep (caar rows)))))
 :hints (("Goal" :cases ((consp rows)) :expand ((len rows) (ts-nw-sections rows))
      :in-theory (union-theories '(endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-nw-all-sixty-four-physical-activations-equal-the-rounded-and-clipped-issued-operands
 (let* ((sections (ts-nw-sections rows)) (pins (ts-frame-row-pins sections)) (after (ts-row-replay pins prior)))
  (implies (and (equal (len rows) 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
                (ts-nw-rows-p rows prior) (ts-nw-aligned-p 0 0 pos (car (ts-nw-prep (caar rows))) prior))
     (and (equal (len pins) 9728) (equal (ts-body-current future after) (list 1 0 98 0 0 0 0 0 pos pos))
          (equal (ts-head-activation-column-word probe after) (ts-nw-column-activation probe 0 rows prior)))))
 :hints (("Goal" :use (ts-nw-first-preparation-in-a-sixty-four-row-frame
       (:instance ts-nw-each-division-supplies-its-column-and-the-whole-frame-is-qualified (row 0) (col probe))
       (:instance ts-frame-the-sixty-four-complete-rows-establish-the-vocabulary-input-frame (sections (ts-nw-sections rows))))
    :in-theory (union-theories '(ts-nw-projection-retains-the-number-of-rows ts-nw-aligned-p ts-qn-env ts-body-current ts-frame-stop-state
                   (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun-sk ts-nw-issued-operands-realize-normalization-p (rows prior normalized tape)
 (forall col (implies (unsigned-byte-p 6 col)
   (equal (logext 16 (ts-nw-column-activation col 0 rows prior))
          (acl2::tp-read (list :n col) normalized (acl2::stories260k-fixed-rom) tape)))))
(local (defthmd ts-nw-each-computed-activation-fits-the-physical-word
 (unsigned-byte-p 16 (ts-nw-column-activation col row rows prior))
 :hints (("Goal" :induct (ts-nw-column-activation col row rows prior)
    :in-theory (union-theories '((:induction ts-nw-column-activation) ts-nw-column-activation ts-nw-reference-activation
       bitops::unsigned-byte-p-of-loghead ts-norm-reference-is-sixteen-bits (:e nfix) (:e <) (:e equal))
     (theory 'minimal-theory))))))
(defthmd ts-nw-the-issued-numerators-and-denominators-establish-the-trained-vocabulary-frame
 (let ((after (ts-row-replay (ts-frame-row-pins (ts-nw-sections rows)) prior)))
 (implies (and (equal (len rows) 64) (unsigned-byte-p 7 pos) (ts-nw-rows-p rows prior)
               (ts-nw-aligned-p 0 0 pos (car (ts-nw-prep (caar rows))) prior)
               (ts-nw-issued-operands-realize-normalization-p rows prior normalized tape))
       (ts-head-logit-frame-realizes-reference-normalization-p after normalized tape)))
 :hints (("Goal" :use ((:instance ts-nw-all-sixty-four-physical-activations-equal-the-rounded-and-clipped-issued-operands
             (future nil) (probe (ts-head-logit-frame-realizes-reference-normalization-p-witness
                        (ts-row-replay (ts-frame-row-pins (ts-nw-sections rows)) prior) normalized tape)))
          (:instance ts-nw-issued-operands-realize-normalization-p-necc (col (ts-head-logit-frame-realizes-reference-normalization-p-witness
                        (ts-row-replay (ts-frame-row-pins (ts-nw-sections rows)) prior) normalized tape))))
     :in-theory (union-theories '(ts-head-logit-frame-realizes-reference-normalization-p ts-nw-each-computed-activation-fits-the-physical-word)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
