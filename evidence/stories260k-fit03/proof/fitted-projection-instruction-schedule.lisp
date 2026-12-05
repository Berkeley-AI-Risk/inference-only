; Derive the clock controls and operand counters of both output projections from reached short instructions.
(in-package "SV")
(include-book "fitted-projection-source-retention"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Instructions with eight clocks in the two output projections.
(defconst *ts-mc-sites* '(53 54 56 84 85 87))
(defun ts-mc-columns (pc) (case pc (54 64) (85 172) (otherwise 1)))
(defun ts-mc-site-p (pc row column ell pos limit)
 (and (member-equal pc *ts-mc-sites*) (unsigned-byte-p 6 row) (unsigned-byte-p 8 column) (< column (ts-mc-columns pc))
   (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)))
(defun ts-mc-coordinate (pc age row column ell pos limit)
 (cond ((not (equal age 8)) (list 1 0 pc age row column 0 ell pos limit))
       ((< (1+ column) (ts-mc-columns pc)) (list 1 0 pc 0 row (1+ column) 0 ell pos limit))
       ((< row 63) (list 1 0 (if (member-equal pc '(56 87)) (1- pc) pc) 0 (1+ row) 0 0 ell pos limit))
       (t (list 1 0 (1+ pc) 0 0 0 0 ell pos limit))))
(defun ts-mc-model-step (pc age row column ell pos limit)
 (let ((s (ts-mc-coordinate pc age row column ell pos limit)) (op (car (s14-progress-decode pc pos))))
   (and (not (ts-engine-status-clock-p op age)) (ts-body-canonical-active-p s)
        (equal (ts-body-next-coordinate s) (ts-mc-coordinate pc (1+ age) row column ell pos limit)))))
(defmacro ts-mc-check (site name)
 `(local (fgl::def-fgl-thm ,name
  (let ((age (loghead 3 age)) (row (loghead 6 row)) (column (loghead 8 column)) (ell (loghead 3 ell))
        (pos (loghead 7 pos)) (limit (loghead 7 limit)))
    (implies (ts-mc-site-p ,site row column ell pos limit) (ts-mc-model-step ,site age row column ell pos limit))) :rule-classes nil)))
(ts-mc-check 53 ts-mc-site-53)
(ts-mc-check 54 ts-mc-site-54)
(ts-mc-check 56 ts-mc-site-56)
(ts-mc-check 84 ts-mc-site-84)
(ts-mc-check 85 ts-mc-site-85)
(ts-mc-check 87 ts-mc-site-87)
(defthmd ts-mc-the-two-projections-follow-their-original-loop-order
 (implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age)) (ts-mc-model-step pc age row column ell pos limit))
 :hints (("Goal" :cases ((equal pc 53) (equal pc 54) (equal pc 56) (equal pc 84) (equal pc 85))
  :use (ts-mc-site-53 ts-mc-site-54 ts-mc-site-56 ts-mc-site-84 ts-mc-site-85 ts-mc-site-87)
  :in-theory (union-theories '(ts-mc-site-p member-equal acl2::loghead-identity (:e member-equal) car-cons cdr-cons
   (:e car) (:e cdr) (:e equal) (:e consp) (:e endp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-mc-the-four-physical-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-mc-coordinate-fields
 (implies (unsigned-byte-p 3 age)
  (let ((s (ts-mc-coordinate pc age row column ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 4 s) row) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-mc-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mc-pc-bounds
 (implies (ts-mc-site-p pc row column ell pos limit) (and (natp pc) (< pc 99)))
 :hints (("Goal" :in-theory (enable ts-mc-site-p member-equal)))))
(defun ts-mc-aligned-p (pc age row column ell pos limit env)
 (and (equal (ts-body-state env) (ts-mc-coordinate pc age row column ell pos limit)) (ts-iter-agrees-p t env) (ts-iter-agrees-p nil env)))
(defthmd ts-mc-one-uncancelled-clock-advances-the-projection-and-retains-both-engine-schedules
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-mc-aligned-p pc age row column ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p pc age env) (ts-mc-aligned-p pc (1+ age) row column ell pos limit next))))
 :hints (("Goal" :use (ts-mc-the-two-projections-follow-their-original-loop-order ts-mc-coordinate-fields ts-mc-pc-bounds
       (:instance ts-mc-the-four-physical-cursor-fields (env (ts-qn-env p prior)))
       (:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env p prior)))
       (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
       (:instance ts-engine-ordinary-fitted-clocks-advance-without-arithmetic-assumptions
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil)
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t)
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-mc-aligned-p ts-mc-model-step ts-qn-env ts-qn-bits-p ts-factor-clock-p
                      ts-factor-rising-env ts-row-state-after car-cons cdr-cons (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-mc-count (n) (if (zp n) 0 (1+ (ts-mc-count (1- n))))))
(local (defthmd ts-mc-index-arithmetic
 (implies (and (posp n) (<= n 8))
  (and (equal (+ 1 (+ -1 n)) n) (natp (1- n)) (unsigned-byte-p 3 (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-mc-following-environment
 (implies (posp n)
   (equal (ts-factor-rising-env (nth (1- n) pins) q (ts-mp-state-at (1- n) pins prior))
          (ts-qn-env q (ts-mp-state-at n pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(ts-factor-rising-env zp posp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mc-advance-index
 (let ((i (1- n)))
 (implies (and (posp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit)
      (ts-nc-live-window-p n pins prior) (ts-mc-aligned-p pc i row column ell pos limit (ts-mp-env-at i pins prior)))
    (and (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))
         (ts-mc-aligned-p pc n row column ell pos limit (ts-qn-env q (ts-mp-state-at n pins prior))))))
 :hints (("Goal" :expand ((ts-nc-live-window-p n pins prior))
    :use (ts-mc-index-arithmetic ts-mc-following-environment
       (:instance ts-mc-one-uncancelled-clock-advances-the-projection-and-retains-both-engine-schedules
             (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-mp-env-at posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mc-one-entry-determines-all-eight-clocks
 (implies (and (natp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
               (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p n pc pins prior) (ts-mc-aligned-p pc n row column ell pos limit (ts-mp-env-at n pins prior))))
 :hints (("Goal" :induct (ts-mc-count n) :in-theory (union-theories '((:induction ts-mc-count) ts-nc-live-window-p ts-ssm-window-p
          zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-mc-index-arithmetic (:instance ts-mc-advance-index (q (nth n pins))))
       :in-theory (union-theories '(ts-mp-env-at ts-nc-live-window-p ts-ssm-window-p posp natp zp) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-ssm-window-p (:e zp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-mc-the-eight-clock-end-state-is-aligned-for-any-next-pin
 (implies (and (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p 8 pins prior)
               (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p 8 pc pins prior)
        (ts-mc-aligned-p pc 8 row column ell pos limit (ts-qn-env q (ts-mp-state-at 8 pins prior)))))
 :hints (("Goal" :use ((:instance ts-mc-one-entry-determines-all-eight-clocks (n 8))
      (:instance ts-mc-one-entry-determines-all-eight-clocks (n 7)) (:instance ts-mc-advance-index (n 8)))
    :expand ((ts-nc-live-window-p 8 pins prior))
    :in-theory (union-theories '((:e natp) (:e posp) (:e binary-+) (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-mc-entry-environment
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-mc-fitted-matrix-counters
 (and (equal (nth 4 (ts-body-state env)) (svex-eval (ts-gain-row) env))
      (equal (nth 5 (ts-body-state env)) (svex-eval (ts-launch-observe :column) env))
      (equal (nth 7 (ts-body-state env)) (svex-eval (ts-launch-observe :layer) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp)
    (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-mc-reference-matrix-counters
 (implies (unsigned-byte-p 3 age)
 (let ((s (ts-mc-coordinate pc age row column ell pos limit)))
    (and (equal (nth 4 s) row) (equal (nth 5 s) column) (equal (nth 7 s) ell))))
 :hints (("Goal" :in-theory (union-theories '(ts-mc-coordinate unsigned-byte-p integer-range-p nth car-cons cdr-cons
     (:e car) (:e cdr) (:e consp) (:e endp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-mc-aligned-projection-observes-original-row-column-and-layer
 (implies (and (unsigned-byte-p 3 age) (ts-mc-aligned-p pc age row column ell pos limit env))
  (and (equal (svex-eval (ts-gain-row) env) row) (equal (svex-eval (ts-launch-observe :column) env) column)
       (equal (svex-eval (ts-launch-observe :layer) env) ell)))
 :hints (("Goal" :use (ts-mc-fitted-matrix-counters ts-mc-reference-matrix-counters)
   :in-theory (union-theories '(ts-mc-aligned-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mc-short-age-is-a-normal-arithmetic-age
 (implies (unsigned-byte-p 3 age) (ts-norm-age-p age))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p ts-norm-age-p natp)))))
(local (defthmd ts-mc-every-short-site-uses-the-projection-write-port
 (implies (ts-mc-site-p pc row column ell pos limit) (member-equal pc *ts-proj-writers*))
 :hints (("Goal" :in-theory (enable ts-mc-site-p member-equal)))))
(local (defthmd ts-mc-derived-output-clock
 (implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age)
        (ts-mc-aligned-p pc age row column ell pos limit env) (ts-factor-clock-p pc age env))
   (ts-ow-clock-p pc age row env))
 :hints (("Goal" :use (ts-mc-aligned-projection-observes-original-row-column-and-layer ts-mc-short-age-is-a-normal-arithmetic-age
      ts-mc-every-short-site-uses-the-projection-write-port)
   :in-theory (union-theories '(ts-ow-clock-p ts-mc-site-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mc-one-reached-projection-instruction-determines-all-addressed-clocks
 (implies (and (natp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
       (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-wd-window-p n pc row pins prior))
 :hints (("Goal" :induct (ts-mc-count n)
    :in-theory (union-theories '((:induction ts-mc-count) ts-wd-window-p ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-mc-index-arithmetic
      (:instance ts-mc-one-entry-determines-all-eight-clocks (n (1- n)))
      (:instance ts-mc-advance-index (q (nth n pins)))
      (:instance ts-mc-derived-output-clock (age (1- n)) (env (ts-mp-env-at (1- n) pins prior))))
    :expand ((ts-wd-window-p n pc row pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-wd-window-p n pc row pins prior)) :in-theory (union-theories '(ts-wd-window-p natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))

; Decode both fitted operand-read coordinates from a single reached MAC.
(local (defthmd ts-mc-first-two-samples-of-eight-live-clocks
 (implies (ts-nc-live-window-p 8 pins prior)
   (and (ts-nc-live-window-p 1 pins prior) (ts-nc-live-window-p 2 pins prior)
        (ts-qn-bits-p (nth 0 pins)) (ts-qn-bits-p (nth 1 pins))))
 :hints (("Goal" :expand ((ts-nc-live-window-p 8 pins prior) (ts-nc-live-window-p 7 pins prior) (ts-nc-live-window-p 6 pins prior) (ts-nc-live-window-p 5 pins prior) (ts-nc-live-window-p 4 pins prior) (ts-nc-live-window-p 3 pins prior) (ts-nc-live-window-p 2 pins prior) (ts-nc-live-window-p 1 pins prior)) :in-theory (union-theories '(ts-nc-live-window-p (:e binary-+) (:e zp) (:e equal))
       (theory 'minimal-theory))))))
(local (defthmd ts-mc-first-two-factor-clocks
 (implies (ts-ssm-window-p 2 pc pins prior)
   (and (ts-factor-clock-p pc 0 (ts-mp-env-at 0 pins prior)) (ts-factor-clock-p pc 1 (ts-mp-env-at 1 pins prior))))
 :hints (("Goal" :expand ((ts-ssm-window-p 2 pc pins prior) (ts-ssm-window-p 1 pc pins prior)) :in-theory (union-theories '(ts-ssm-window-p (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-mc-matrix-dimensions
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) row column ell pos limit))
  (and (natp ell) (< ell 5) (unsigned-byte-p 6 row) (natp column) (< column (ts-pr-columns pc))))
 :hints (("Goal" :in-theory (enable ts-mc-site-p ts-wd-mac ts-pr-columns ts-mc-columns unsigned-byte-p integer-range-p natp)))))
(defthmd ts-mc-entry-to-either-multiply-add-establishes-every-required-read-coordinate
 (let ((mac (ts-wd-mac pc)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row column ell pos limit)
               (ts-nc-live-window-p 8 pins prior) (ts-mc-aligned-p mac 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
    (ts-pair-coordinates-p pc ell row column pins prior)))
 :hints (("Goal" :use (ts-mc-first-two-samples-of-eight-live-clocks ts-mc-matrix-dimensions
      (:instance ts-mc-first-two-factor-clocks (pc (ts-wd-mac pc)))
      (:instance ts-mc-one-entry-determines-all-eight-clocks (n 1) (pc (ts-wd-mac pc)))
      (:instance ts-mc-one-entry-determines-all-eight-clocks (n 2) (pc (ts-wd-mac pc)))
      (:instance ts-mc-aligned-projection-observes-original-row-column-and-layer (pc (ts-wd-mac pc)) (age 0) (env (ts-mp-env-at 0 pins prior)))
      (:instance ts-mc-aligned-projection-observes-original-row-column-and-layer (pc (ts-wd-mac pc)) (age 1) (env (ts-mp-env-at 1 pins prior))))
    :in-theory (union-theories '(ts-pair-coordinates-p (:e natp) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The short clear and clip operations share a single defined auxiliary input on the attention path.
(defun ts-mc-short-defined-p (pc pins prior)
 (implies (member-equal pc '(53 54 56)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
(local (defthmd ts-mc-one-clear-or-clip-clock-is-ready
 (let ((i (1- n)) (env (ts-mp-env-at (1- n) pins prior)))
  (implies (and (posp n) (<= n 8) (ts-ps-site-p pc) (ts-mc-site-p pc row column ell pos limit)
       (ts-nc-live-window-p n pins prior) (ts-mc-short-defined-p pc pins prior)
       (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-qn-bits-p (nth i pins)) (ts-ow-clock-p pc i row env) (ts-ps-ready-p pc i env))))
 :hints (("Goal" :use (ts-mc-index-arithmetic (:instance ts-mc-short-age-is-a-normal-arithmetic-age (age (1- n)))
    (:instance ts-mc-one-entry-determines-all-eight-clocks (n (1- n))) (:instance ts-mc-advance-index (q (nth n pins)))
    (:instance ts-mc-derived-output-clock (age (1- n)) (env (ts-mp-env-at (1- n) pins prior))))
   :expand ((ts-nc-live-window-p n pins prior))
   :in-theory (union-theories '(ts-mc-short-defined-p ts-ps-site-p ts-ps-ready-p member-equal car-cons cdr-cons
      posp zp (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mc-entry-to-clear-or-clip-establishes-the-full-write-window
 (implies (and (natp n) (<= n 8) (ts-ps-site-p pc) (ts-mc-site-p pc row column ell pos limit)
     (ts-nc-live-window-p n pins prior) (ts-mc-short-defined-p pc pins prior)
     (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)))
   (ts-ps-window-p n pc row pins prior))
 :hints (("Goal" :induct (ts-mc-count n) :in-theory (union-theories '((:induction ts-mc-count) ts-nc-live-window-p ts-ps-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-mc-index-arithmetic ts-mc-one-clear-or-clip-clock-is-ready)
    :expand ((ts-nc-live-window-p n pins prior) (ts-ps-window-p n pc row pins prior))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-ps-window-p natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))
