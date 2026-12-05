; Follow the fitted residual control from one entry to the original final-layer result and the committed sampled token.
(in-package "SV")
(include-book "fitted-projection-residual-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Instruction rollover selects the next row, layer, token position or vocabulary head.
(defun ts-pc-site-p (pc row ell pos limit)
 (and (member-equal pc '(57 58 88 89)) (unsigned-byte-p 6 row) (unsigned-byte-p 3 ell) (< ell 5)
      (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)))
(defun ts-pc-coordinate (pc age row ell pos limit)
 (cond ((not (equal age 8)) (list 1 0 pc age row 0 0 ell pos limit))
       ((member-equal pc '(57 88)) (list 1 0 (1+ pc) 0 row 0 0 ell pos limit))
       ((< row 63) (list 1 0 (1- pc) 0 (1+ row) 0 0 ell pos limit))
       ((equal pc 58) (list 1 0 59 0 0 0 0 ell pos limit))
       ((< ell 4) (list 1 0 2 0 0 0 0 (1+ ell) pos limit))
       ((< pos limit) (list 1 0 0 0 0 0 0 0 (1+ pos) limit))
       (t (list 1 0 90 0 0 0 0 0 pos limit))))
(defun ts-pc-program-step (pc age row ell pos limit)
 (let ((s (ts-pc-coordinate pc age row ell pos limit)) (op (car (s14-progress-decode pc pos))))
   (and (not (ts-engine-status-clock-p op age)) (ts-body-canonical-active-p s)
        (equal (ts-body-next-coordinate s) (ts-pc-coordinate pc (1+ age) row ell pos limit)))))
(defmacro ts-pc-site (pc name)
 `(local (fgl::def-fgl-thm ,name
   (let ((age (loghead 3 age)) (row (loghead 6 row)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
     (implies (ts-pc-site-p ,pc row ell pos limit) (ts-pc-program-step ,pc age row ell pos limit))) :rule-classes nil)))
(ts-pc-site 57 ts-pc-check-57)
(ts-pc-site 58 ts-pc-check-58)
(ts-pc-site 88 ts-pc-check-88)
(ts-pc-site 89 ts-pc-check-89)
(defthmd ts-pc-all-four-residual-instructions-follow-the-reference-program
 (implies (and (ts-pc-site-p pc row ell pos limit) (unsigned-byte-p 3 age)) (ts-pc-program-step pc age row ell pos limit))
 :hints (("Goal" :cases ((equal pc 57) (equal pc 58) (equal pc 88))
   :use (ts-pc-check-57 ts-pc-check-58 ts-pc-check-88 ts-pc-check-89)
   :in-theory (union-theories '(ts-pc-site-p member-equal acl2::loghead-identity (:e member-equal) car-cons cdr-cons
     (:e car) (:e cdr) (:e equal) (:e consp) (:e endp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-pc-the-four-physical-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-pc-coordinate-fields
 (implies (unsigned-byte-p 3 age)
  (let ((s (ts-pc-coordinate pc age row ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 4 s) row) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-pc-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pc-pc-bounds
 (implies (ts-pc-site-p pc row ell pos limit) (and (natp pc) (< pc 99)))
 :hints (("Goal" :in-theory (enable ts-pc-site-p member-equal)))))
(defun ts-pc-aligned-p (pc age row ell pos limit env)
 (and (equal (ts-body-state env) (ts-pc-coordinate pc age row ell pos limit)) (ts-iter-agrees-p t env)))
(defthmd ts-pc-one-uncancelled-clock-advances-the-row-and-retains-root-alignment
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (ts-pc-site-p pc row ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-pc-aligned-p pc age row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p pc age env) (ts-pc-aligned-p pc (1+ age) row ell pos limit next))))
 :hints (("Goal" :use (ts-pc-all-four-residual-instructions-follow-the-reference-program ts-pc-coordinate-fields ts-pc-pc-bounds
       (:instance ts-pc-the-four-physical-cursor-fields (env (ts-qn-env p prior)))
       (:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env p prior)))
       (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
       (:instance ts-engine-ordinary-fitted-clocks-advance-without-arithmetic-assumptions
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
       (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t)
                (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-pc-aligned-p ts-pc-program-step ts-qn-env ts-qn-bits-p ts-factor-clock-p
                      ts-factor-rising-env ts-row-state-after car-cons cdr-cons (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defun ts-pc-count (n) (if (zp n) 0 (1+ (ts-pc-count (1- n))))))
(local (defthmd ts-pc-index-arithmetic
 (implies (and (posp n) (<= n 8))
  (and (equal (+ 1 (+ -1 n)) n) (natp (1- n)) (unsigned-byte-p 3 (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-pc-following-environment
 (implies (posp n)
   (equal (ts-factor-rising-env (nth (1- n) pins) q (ts-mp-state-at (1- n) pins prior))
          (ts-qn-env q (ts-mp-state-at n pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(ts-factor-rising-env zp posp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pc-advance-index
 (let ((i (1- n)))
 (implies (and (posp n) (<= n 8) (ts-pc-site-p pc row ell pos limit)
      (ts-nc-live-window-p n pins prior) (ts-pc-aligned-p pc i row ell pos limit (ts-mp-env-at i pins prior)))
    (and (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))
         (ts-pc-aligned-p pc n row ell pos limit (ts-qn-env q (ts-mp-state-at n pins prior))))))
 :hints (("Goal" :expand ((ts-nc-live-window-p n pins prior))
    :use (ts-pc-index-arithmetic ts-pc-following-environment
       (:instance ts-pc-one-uncancelled-clock-advances-the-row-and-retains-root-alignment
             (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-mp-env-at posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pc-one-entry-determines-all-eight-clocks
 (implies (and (natp n) (<= n 8) (ts-pc-site-p pc row ell pos limit) (ts-nc-live-window-p n pins prior)
               (ts-pc-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p n pc pins prior) (ts-pc-aligned-p pc n row ell pos limit (ts-mp-env-at n pins prior))))
 :hints (("Goal" :induct (ts-pc-count n) :in-theory (union-theories '((:induction ts-pc-count) ts-nc-live-window-p ts-ssm-window-p
          zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-pc-index-arithmetic (:instance ts-pc-advance-index (q (nth n pins))))
       :in-theory (union-theories '(ts-mp-env-at ts-nc-live-window-p ts-ssm-window-p posp natp zp) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-ssm-window-p (:e zp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-pc-the-eight-clock-end-state-is-aligned-for-any-next-pin
 (implies (and (ts-pc-site-p pc row ell pos limit) (ts-nc-live-window-p 8 pins prior)
               (ts-pc-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-ssm-window-p 8 pc pins prior)
        (ts-pc-aligned-p pc 8 row ell pos limit (ts-qn-env q (ts-mp-state-at 8 pins prior)))))
 :hints (("Goal" :use ((:instance ts-pc-one-entry-determines-all-eight-clocks (n 8))
      (:instance ts-pc-one-entry-determines-all-eight-clocks (n 7)) (:instance ts-pc-advance-index (n 8)))
    :expand ((ts-nc-live-window-p 8 pins prior))
    :in-theory (union-theories '((:e natp) (:e posp) (:e binary-+) (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-pc-entry-environment
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-pc-current-row-selected
 (equal (nth 4 (ts-body-state env)) (svex-eval (ts-gain-row) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr)
       (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))


; Derive every read and write window from uncancelled pins and the entry coordinate.
(defun ts-pc-issue-defined-p (pc pins prior)
 (implies (member-equal pc '(57 58))
   (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
(local (defthmd ts-pc-alignment-identifies-the-physical-row
 (implies (and (unsigned-byte-p 3 age) (ts-pc-aligned-p pc age row ell pos limit env))
          (equal (svex-eval (ts-gain-row) env) row))
 :hints (("Goal" :use (ts-pc-coordinate-fields ts-pc-current-row-selected)
    :in-theory (union-theories '(ts-pc-aligned-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pc-first-two-live-clocks
 (implies (ts-nc-live-window-p 8 pins prior) (ts-nc-live-window-p 1 pins prior))
 :hints (("Goal" :expand ((ts-nc-live-window-p 8 pins prior) (ts-nc-live-window-p 7 pins prior) (ts-nc-live-window-p 6 pins prior) (ts-nc-live-window-p 5 pins prior) (ts-nc-live-window-p 4 pins prior) (ts-nc-live-window-p 3 pins prior) (ts-nc-live-window-p 2 pins prior))
      :in-theory (union-theories '((:e zp) (:e binary-+)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pc-addition-entry-enforces-the-physical-read-window
 (implies (and (member-equal pc '(57 88)) (ts-pc-site-p pc row ell pos limit)
               (ts-pc-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior))
               (ts-nc-live-window-p 8 pins prior) (ts-pc-issue-defined-p pc pins prior))
    (ts-ap-window-p pc row pins prior))
 :hints (("Goal" :use ((:instance ts-pc-one-entry-determines-all-eight-clocks (n 8))
   (:instance ts-pc-one-entry-determines-all-eight-clocks (n 1)) ts-pc-first-two-live-clocks
   (:instance ts-pc-alignment-identifies-the-physical-row (age 0) (env (ts-mp-env-at 0 pins prior)))
   (:instance ts-pc-alignment-identifies-the-physical-row (age 1) (env (ts-mp-env-at 1 pins prior))))
   :in-theory (union-theories '(ts-ap-window-p ts-pc-site-p ts-pc-issue-defined-p member-equal (:e member-equal)
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal) (:e natp) (:e unsigned-byte-p) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-pc-correct-age
 (implies (unsigned-byte-p 3 age) (ts-norm-age-p age))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p ts-norm-age-p member-equal)))))
(local (defthmd ts-pc-clip-clock
 (let ((i (1- n)) (env (ts-mp-env-at (1- n) pins prior)))
  (implies (and (posp n) (<= n 8) (member-equal pc '(58 89)) (ts-pc-site-p pc row ell pos limit)
       (ts-nc-live-window-p n pins prior) (ts-pc-issue-defined-p pc pins prior)
       (ts-pc-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)))
      (and (ts-qn-bits-p (nth i pins)) (ts-rw-clock-p pc i row env) (ts-rw-scalar-ready pc i env))))
 :hints (("Goal" :use (ts-pc-index-arithmetic (:instance ts-pc-correct-age (age (1- n)))
       (:instance ts-pc-one-entry-determines-all-eight-clocks (n (1- n)))
       (:instance ts-pc-advance-index (q (nth n pins)))
       (:instance ts-pc-alignment-identifies-the-physical-row (age (1- n)) (env (ts-mp-env-at (1- n) pins prior))))
   :expand ((ts-nc-live-window-p n pins prior))
   :in-theory (union-theories '(ts-rw-clock-p ts-rw-scalar-ready ts-rw-site-p ts-pc-issue-defined-p ts-pc-site-p
      member-equal posp zp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pc-clipping-entry-enforces-the-physical-store-window
 (implies (and (natp n) (<= n 8) (member-equal pc '(58 89)) (ts-pc-site-p pc row ell pos limit)
      (ts-nc-live-window-p n pins prior) (ts-pc-issue-defined-p pc pins prior)
      (ts-pc-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)))
       (ts-rw-window-p n pc row pins prior))
 :hints (("Goal" :induct (ts-pc-count n)
      :in-theory (union-theories '((:induction ts-pc-count) ts-rw-window-p ts-nc-live-window-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-pc-index-arithmetic ts-pc-clip-clock)
    :in-theory (union-theories '(ts-rw-window-p ts-nc-live-window-p posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-rw-window-p zp natp (:e zp)) (theory 'minimal-theory)))))
(defun ts-pc-pair-live-p (pc adds clips prior)
 (let ((mid (ts-mp-state-at 8 adds prior)))
  (and (equal (len adds) 8) (equal (len clips) 8)
       (ts-nc-live-window-p 8 adds prior) (ts-pc-issue-defined-p pc adds prior)
       (ts-nc-live-window-p 8 clips mid) (ts-pc-issue-defined-p (1+ pc) clips mid))))
(local (defthmd ts-pc-addition-enters-clipping-on-the-same-row
 (implies (and (member-equal pc '(57 88)) (ts-pc-site-p pc row ell pos limit))
   (and (member-equal (1+ pc) '(58 89)) (ts-pc-site-p (1+ pc) row ell pos limit)
    (equal (ts-pc-aligned-p pc 8 row ell pos limit env) (ts-pc-aligned-p (1+ pc) 0 row ell pos limit env))))
 :hints (("Goal" :in-theory (union-theories '(ts-pc-site-p ts-pc-aligned-p ts-pc-coordinate member-equal car-cons cdr-cons
 (:e endp) (:e consp) (:e car) (:e cdr) (:e equal) (:e binary-+) (:e member-equal)) (theory 'minimal-theory))))))
(defthmd ts-pc-one-reached-row-determines-both-instructions-and-the-successor
 (implies (and (member-equal pc '(57 88)) (ts-pc-site-p pc row ell pos limit)
   (ts-pc-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 adds prior)) (ts-pc-pair-live-p pc adds clips prior))
  (and (ts-ap-row-p pc row adds clips prior)
       (ts-pc-aligned-p (1+ pc) 8 row ell pos limit (ts-qn-env q (ts-ap-after-row adds clips prior)))))
 :hints (("Goal" :use (
      (:instance ts-pc-addition-entry-enforces-the-physical-read-window (pins adds))
      (:instance ts-pc-the-eight-clock-end-state-is-aligned-for-any-next-pin (pins adds) (q (nth 0 clips)))
      (:instance ts-pc-addition-enters-clipping-on-the-same-row (env (ts-qn-env (nth 0 clips) (ts-mp-state-at 8 adds prior))))
      (:instance ts-pc-clipping-entry-enforces-the-physical-store-window
            (pc (1+ pc)) (n 8) (pins clips) (prior (ts-mp-state-at 8 adds prior)))
      (:instance ts-pc-the-eight-clock-end-state-is-aligned-for-any-next-pin
            (pc (1+ pc)) (pins clips) (prior (ts-mp-state-at 8 adds prior))))
   :in-theory (union-theories '(ts-pc-pair-live-p ts-ap-row-p ts-ap-after-row ts-pc-entry-environment
                      (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Iterate the physical instruction pair through all 64 rows.
(defun ts-pc-next-pin (records next) (if (consp records) (nth 0 (caar records)) next))
(defun ts-pc-live-rows (n pc records prior)
 (if (zp n) (endp records)
  (and (consp records) (ts-pc-pair-live-p pc (caar records) (cadar records) prior)
       (ts-pc-live-rows (1- n) pc (cdr records) (ts-ap-after-row (caar records) (cadar records) prior)))))
(defun ts-pc-scan-aligned (n pc records next ell pos limit prior)
 (let ((env (ts-qn-env (ts-pc-next-pin records next) prior)))
  (if (zp n) (ts-pc-aligned-p (1+ pc) 8 63 ell pos limit env)
       (ts-pc-aligned-p pc 0 (- 64 n) ell pos limit env))))
(local (defthmd ts-pc-scan-range
 (implies (and (posp n) (<= n 64))
   (and (unsigned-byte-p 6 (- 64 n)) (equal (+ 1 (- 64 n)) (- 64 (1- n))) (natp (1- n))
        (<= (1- n) 64) (equal (equal (- 64 n) 63) (equal n 1)) (equal (< (- 64 n) 63) (< 1 n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))

(local (defthmd ts-pc-every-row-is-in-the-same-layer-domain
 (implies (and (ts-pc-site-p pc 0 ell pos limit) (unsigned-byte-p 6 row)) (ts-pc-site-p pc row ell pos limit))
 :hints (("Goal" :in-theory (union-theories '(ts-pc-site-p) (theory 'minimal-theory))))))
(local (defthmd ts-pc-next-row-or-block
 (implies (and (member-equal pc '(57 88)) (< row 63) (ts-pc-aligned-p (1+ pc) 8 row ell pos limit env))
       (ts-pc-aligned-p pc 0 (1+ row) ell pos limit env))
 :hints (("Goal" :in-theory (union-theories '(ts-pc-aligned-p ts-pc-coordinate member-equal car-cons cdr-cons
 (:e binary-+) (:e equal) (:e car) (:e cdr) (:e endp) (:e consp) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pc-live-row-assumptions
 (implies (and (posp n) (ts-pc-live-rows n pc records prior))
  (and (consp records) (ts-pc-pair-live-p pc (caar records) (cadar records) prior)
       (ts-pc-live-rows (1- n) pc (cdr records) (ts-ap-after-row (caar records) (cadar records) prior))))
 :hints (("Goal" :expand ((ts-pc-live-rows n pc records prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory))))))
(local (defthmd ts-pc-row-supplies-successor
 (let ((after (ts-ap-after-row (caar records) (cadar records) prior)))
 (implies (and (posp n) (<= n 64) (member-equal pc '(57 88)) (ts-pc-site-p pc 0 ell pos limit)
               (ts-pc-live-rows n pc records prior) (ts-pc-scan-aligned n pc records next ell pos limit prior))
   (and (ts-ap-row-p pc (- 64 n) (caar records) (cadar records) prior)
        (ts-pc-scan-aligned (1- n) pc (cdr records) next ell pos limit after))))
 :hints (("Goal" :use (ts-pc-live-row-assumptions ts-pc-scan-range
     (:instance ts-pc-every-row-is-in-the-same-layer-domain (row (- 64 n)))
     (:instance ts-pc-one-reached-row-determines-both-instructions-and-the-successor
       (adds (caar records)) (clips (cadar records)) (row (- 64 n)) (q (ts-pc-next-pin (cdr records) next)))
     (:instance ts-pc-next-row-or-block (row (- 64 n)) (env (ts-qn-env (ts-pc-next-pin (cdr records) next)
                                (ts-ap-after-row (caar records) (cadar records) prior)))))
    :expand ((ts-pc-live-rows n pc records prior) (ts-pc-live-rows 1 pc records prior))
    :in-theory (union-theories '(ts-pc-scan-aligned ts-pc-next-pin ts-pc-entry-environment posp natp zp (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pc-a-single-reached-entry-controls-every-remaining-residual-update
 (implies (and (natp n) (<= n 64) (member-equal pc '(57 88)) (ts-pc-site-p pc 0 ell pos limit)
       (ts-pc-live-rows n pc records prior) (ts-pc-scan-aligned n pc records next ell pos limit prior))
   (and (ts-pv-rows-p n (- 64 n) pc records prior)
        (ts-pc-aligned-p (1+ pc) 8 63 ell pos limit (ts-qn-env next (ts-pv-after n records prior)))))
 :hints (("Goal" :induct (ts-pv-after n records prior)
   :in-theory (union-theories '((:induction ts-pv-after) ts-pv-after ts-pc-live-rows ts-pv-rows-p zp natp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-pc-row-supplies-successor ts-pc-scan-range)
    :in-theory (union-theories '(ts-pv-after ts-pc-live-rows ts-pv-rows-p posp natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-pc-scan-aligned ts-pc-next-pin ts-pv-after ts-pc-live-rows ts-pv-rows-p endp zp natp
          (:e zp) (:e equal)) (theory 'minimal-theory)))))

; Link the last residual of the last layer to final normalization and sampling.
(defthmd ts-pc-one-entry-executes-the-entire-corresponding-model-residual
 (let* ((rom (acl2::stories260k-fixed-rom)) (block (acl2::s14-residual-block ell pos))
        (out (acl2::tp-run-block (acl2::tp-count block) block ram rom tape)) (after (ts-pv-after 64 records prior)))
 (implies (and (member-equal pc '(57 88)) (ts-pc-site-p pc 0 ell pos limit)
   (ts-pc-live-rows 64 pc records prior) (ts-pc-aligned-p pc 0 0 ell pos limit (ts-qn-env (ts-pc-next-pin records q) prior))
   (ts-ref-x-ram-agrees-p prior ram tape) (ts-pv-output-agrees-p prior ram tape))
  (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
       (ts-pc-aligned-p (1+ pc) 8 63 ell pos limit (ts-qn-env q after)))))
 :hints (("Goal" :use ((:instance ts-pc-a-single-reached-entry-controls-every-remaining-residual-update (n 64) (next q))
            ts-pv-all-sixty-four-physical-residuals-match-the-original-transformer-block)
    :in-theory (union-theories '(ts-pc-scan-aligned (:e zp) (:e natp) (:e <) (:e binary-+) (:e unary--) (:e equal))
                                (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-pc-one-reference-block-as-a-plan
 (equal (acl2::tp-run-plan (list b) ram rom tape) (acl2::tp-run-block (acl2::tp-count b) b ram rom tape))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-run-plan car-cons cdr-cons (:e car) (:e cdr) (:e atom) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pc-final-residual-completes-the-executable-layer
 (let* ((rom (acl2::stories260k-fixed-rom)) (b (acl2::s14-residual-block ell pos))
         (before (acl2::s14-m1-layer-state 42 ell pos ram rom tape)))
    (equal (acl2::tp-run-block (acl2::tp-count b) b before rom tape)
           (acl2::tp-run-plan (acl2::tp-layer ell pos) ram rom tape)))
 :hints (("Goal" :use ((:instance acl2::s14-layer-has-two-identical-residual-blocks (acl2::ell ell) (acl2::pos pos))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 42 (acl2::tp-layer ell pos))) (acl2::q (list (acl2::s14-residual-block ell pos)))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(acl2::s14-m1-layer-state ts-pc-one-reference-block-as-a-plan) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pc-last-position-reaches-final-normalization
 (implies (unsigned-byte-p 7 pos)
   (and (ts-pc-site-p 88 0 4 pos pos) (ts-nc-site-p 90 0 0 pos pos)
      (equal (ts-pc-aligned-p 89 8 63 4 pos pos env) (ts-nc-aligned-p 90 0 0 0 pos pos env))))
 :hints (("Goal" :in-theory (union-theories '(ts-pc-aligned-p ts-pc-coordinate ts-nc-aligned-p ts-nc-coordinate
     ts-nc-site-p ts-pc-site-p (:e unsigned-byte-p) (:e member-equal) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pc-the-last-fitted-residual-establishes-the-original-layer-output-at-head-entry
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 42 4 pos ram rom tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape)) (after (ts-pv-after 64 records prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-pc-live-rows 64 88 records prior)
     (ts-pc-aligned-p 88 0 0 4 pos pos (ts-qn-env (ts-pc-next-pin records q) prior))
     (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape))
    (and (ts-ref-x-ram-agrees-p after out tape) (ts-nc-aligned-p 90 0 0 0 pos pos (ts-qn-env q after)))))
 :hints (("Goal" :use ((:instance ts-pc-one-entry-executes-the-entire-corresponding-model-residual
        (ram (acl2::s14-m1-layer-state 42 4 pos ram (acl2::stories260k-fixed-rom) tape)) (pc 88) (ell 4) (limit pos))
      (:instance ts-pc-final-residual-completes-the-executable-layer (ell 4))
      (:instance ts-pc-last-position-reaches-final-normalization (env (ts-qn-env q (ts-pv-after 64 records prior)))))
   :in-theory (union-theories '((:e binary-+) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-pc-normalization-pins-p (clear chunks scale read hold issue digits terminal held store prior)
 (let ((root (ts-clear-root-entry clear chunks scale prior)))
   (and (equal (len clear) 8) (equal (len scale) 8) (ts-nc-live-window-p 8 clear prior)
        (ts-nc-live-rows 64 chunks (ts-mp-state-at 8 clear prior))
        (ts-nc-live-window-p 8 scale (ts-clear-scan-end clear chunks prior))
        (equal (len digits) 22) (equal (len held) 101)
        (ts-clearing-clock-pins-p (ts-rad-window-pins read hold issue digits terminal held store) root))))
(defun ts-pc-head-clock-trace-p (clear chunks scale read hold issue digits terminal held store prior gains clears head-pins)
 (let* ((pins (ts-rad-window-pins read hold issue digits terminal held store))
        (after (ts-join-after-root clear chunks scale pins prior)) (frame (ts-ret-after 64 gains after)))
   (and (ts-pc-normalization-pins-p clear chunks scale read hold issue digits terminal held store prior)
        (ts-ret-trace-p 64 gains after) (ts-iter-agrees-p nil (ts-qn-env (ts-ret-next-pin gains (car clears)) after))
        (ts-join-score-clocks-p clears head-pins frame))))
(local (defthmd ts-pc-head-inputs-follow-from-the-reached-residual
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 42 4 pos ram rom tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape)) (after (ts-pv-after 64 records prior)))
 (implies (and (unsigned-byte-p 7 pos) (ts-pc-live-rows 64 88 records prior)
     (ts-pc-aligned-p 88 0 0 4 pos pos (ts-qn-env (ts-pc-next-pin records (nth 0 clear)) prior))
     (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins))
   (ts-join-source-to-head-p pos clear chunks scale read hold issue digits terminal held store after out tape gains clears head-pins)))
 :hints (("Goal" :use ((:instance ts-pc-the-last-fitted-residual-establishes-the-original-layer-output-at-head-entry (q (nth 0 clear)))
            (:instance ts-pc-last-position-reaches-final-normalization (env (ts-mp-env-at 0 clear (ts-pv-after 64 records prior)))))
  :in-theory (union-theories '(ts-join-source-to-head-p ts-join-window-p ts-nc-entry-p ts-pc-head-clock-trace-p
              ts-pc-normalization-pins-p ts-pc-entry-environment (:e member-equal) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pc-the-last-trained-residual-through-sampling-commits-the-reference-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (before (acl2::s14-m1-layer-state 42 4 pos ram rom tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape)) (after (ts-pv-after 64 records prior))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-pc-live-rows 64 88 records prior)
     (ts-pc-aligned-p 88 0 0 4 pos pos (ts-qn-env (ts-pc-next-pin records (nth 0 clear)) prior))
     (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-pc-head-inputs-follow-from-the-reached-residual
         (:instance ts-join-a-completed-temperature-one-step-writes-the-sampled-token-from-the-original-residual
           (records gains) (prior (ts-pv-after 64 records prior))
           (ram (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))))
      :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
