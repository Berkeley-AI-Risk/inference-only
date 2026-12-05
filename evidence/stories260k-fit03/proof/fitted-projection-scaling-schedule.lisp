; Join all 64 projection divisions and clips to the trained matrix computation and residual entry.
(in-package "SV")
(include-book "fitted-projection-divider-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defthmd ts-sc-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-sc-coordinate-fields
 (implies (unsigned-byte-p 3 age)
  (let ((s (ts-mc-coordinate pc age row column ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 4 s) row) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-mc-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sc-pc-bounds
 (implies (ts-mc-site-p pc row column ell pos limit) (and (natp pc) (< pc 99)))
 :hints (("Goal" :in-theory (enable ts-mc-site-p member-equal)))))
(local (defthmd ts-sc-pc-and-age
 (implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age) (ts-mc-aligned-p pc age row column ell pos limit env))
  (and (< (nth 2 (ts-body-state env)) 99) (< (svex-eval (ts-launch-observe :pc) env) 99) (ts-div-source-ready-p env)))
 :hints (("Goal" :use (ts-sc-cursor-fields ts-sc-coordinate-fields ts-sc-pc-bounds)
   :in-theory (union-theories '(ts-mc-site-p ts-mc-aligned-p ts-div-source-ready-p ts-div-source-case member-equal
      car-cons cdr-cons (:e car) (:e cdr) (:e equal) (:e member-equal) (:e consp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
; All six short instructions in the projection have fixed divisors or do no division.
(local (defthmd ts-sc-flags-on-one-ordinary-projection-clock
 (let ((env (ts-qn-env p prior)))
 (implies (and (ts-mc-site-p pc row column ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
          (ts-mc-aligned-p pc age row column ell pos limit env) (ts-div-safe-flags-p env)
          (equal (svex-eval (ts-control-cancel-form) env) 0))
   (ts-div-safe-flags-p (ts-factor-rising-env p q prior))))
 :hints (("Goal" :use (ts-mc-the-two-projections-follow-their-original-loop-order
   (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env p prior)))
   (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil) (env (ts-qn-env p prior)))
   (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
   (:instance ts-sc-pc-and-age (env (ts-qn-env p prior))))
  :in-theory (union-theories '(ts-mc-aligned-p ts-mc-model-step ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after
       car-cons cdr-cons (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-sc-count (n) (if (zp n) 0 (1+ (ts-sc-count (1- n))))))
(local (defthmd ts-sc-index-arithmetic
 (implies (and (posp n) (<= n 8))
  (and (equal (+ 1 (+ -1 n)) n) (natp (1- n)) (unsigned-byte-p 3 (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-sc-following-environment
 (implies (posp n)
   (equal (ts-factor-rising-env (nth (1- n) pins) q (ts-mp-state-at (1- n) pins prior))
          (ts-qn-env q (ts-mp-state-at n pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(ts-factor-rising-env zp posp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sc-flags-follow-index
 (let ((i (1- n)))
 (implies (and (posp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
    (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)) (ts-div-safe-flags-p (ts-mp-env-at i pins prior)))
    (ts-div-safe-flags-p (ts-qn-env q (ts-mp-state-at n pins prior)))))
 :hints (("Goal" :expand ((ts-nc-live-window-p n pins prior))
    :use (ts-sc-index-arithmetic ts-sc-following-environment (:instance ts-mc-one-entry-determines-all-eight-clocks (n (1- n)))
     (:instance ts-sc-flags-on-one-ordinary-projection-clock (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-mp-env-at posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sc-live-prefix-holds-fault-flags
 (implies (and (natp n) (<= n 8) (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p n pins prior)
    (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)) (ts-div-safe-flags-p (ts-mp-env-at 0 pins prior)))
   (ts-div-safe-flags-p (ts-mp-env-at n pins prior)))
 :hints (("Goal" :induct (ts-sc-count n) :in-theory (union-theories '((:induction ts-sc-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-sc-index-arithmetic (:instance ts-sc-flags-follow-index (q (nth n pins))))
     :expand ((ts-nc-live-window-p n pins prior))
     :in-theory (union-theories '(ts-mp-env-at posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sc-any-short-projection-instruction-retains-both-safe-divider-flags
 (implies (and (ts-mc-site-p pc row column ell pos limit) (ts-nc-live-window-p 8 pins prior)
    (ts-mc-aligned-p pc 0 row column ell pos limit (ts-mp-env-at 0 pins prior)) (ts-div-safe-flags-p (ts-mp-env-at 0 pins prior)))
   (ts-div-safe-flags-p (ts-qn-env q (ts-mp-state-at 8 pins prior))))
 :hints (("Goal" :use ((:instance ts-sc-live-prefix-holds-fault-flags (n 7)) (:instance ts-sc-flags-follow-index (n 8)))
    :expand ((ts-nc-live-window-p 8 pins prior))
    :in-theory (union-theories '((:e natp) (:e posp) (:e binary-+) (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthm ts-sc-range
 (implies (and (natp row) (posp n) (<= (+ n row) 64))
  (and (unsigned-byte-p 6 row) (< row 64) (natp (1+ row)) (natp (1- n))
       (equal (+ (1- n) (1+ row)) (+ n row)) (<= (+ (1- n) (1+ row)) 64)
       (implies (not (< (1+ row) 64)) (equal row 63))))
 :rule-classes nil :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(defun ts-sc-live-row (pc read hold issue digits terminal held store clips prior)
 (let* ((pins (ts-pr-division-pins read hold issue digits terminal held store)) (clipping (ts-row-replay pins prior)))
  (and (equal (len digits) 63) (equal (len held) 60) (ts-clearing-clock-pins-p pins prior)
       (ts-ds-aux-at-issue pc issue read hold prior) (equal (len clips) 8)
       (ts-nc-live-window-p 8 clips clipping) (ts-mc-short-defined-p (1+ pc) clips clipping))))
(defun ts-sc-row-entry (pc row ell pos limit env)
 (if (< row 64) (ts-ds-aligned-p pc 0 row ell pos limit env)
   (and (equal (ts-body-state env) (list 1 0 (+ 2 pc) 0 0 0 0 ell pos limit))
        (ts-iter-agrees-p t env) (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env))))
(local (defthmd ts-sc-clipping-is-a-projection-store
 (implies (member-equal pc '(55 86)) (ts-ps-site-p (1+ pc)))
 :hints (("Goal" :in-theory (enable ts-ps-site-p member-equal)))))
(local (defthmd ts-sc-clip-finish-starts-the-next-division-or-the-residual
 (implies (and (ts-ds-domain pc row ell pos limit)
   (ts-mc-aligned-p (1+ pc) 8 row 0 ell pos limit env) (ts-div-safe-flags-p env))
   (ts-sc-row-entry pc (1+ row) ell pos limit env))
 :hints (("Goal" :cases ((equal pc 55) (< row 63)) :use ((:instance ts-sc-range (n 1)))
    :in-theory (union-theories '(ts-ds-domain ts-sc-row-entry ts-ds-aligned-p ts-ds-coordinate ts-mc-aligned-p ts-mc-coordinate
       ts-mc-columns integer-range-p unsigned-byte-p member-equal (:e expt) (:e member-equal) (:e binary-+) (:e unary--)
       (:e car) (:e cdr) (:e consp) car-cons cdr-cons (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sc-clip-start-env
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-sc-one-reached-scaling-row-determines-the-division-clip-and-successor
 (let ((after (ts-pr-finish-row read hold issue digits terminal held store clips prior)))
 (implies (and (ts-ds-domain pc row ell pos limit)
       (ts-sc-live-row pc read hold issue digits terminal held store clips prior)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env read prior)))
   (and (ts-pr-scale-row-p pc row read hold issue digits terminal held store clips prior)
        (ts-sc-row-entry pc (1+ row) ell pos limit (ts-qn-env next after)))))
 :hints (("Goal" :use (
   (:instance ts-ds-one-reached-division-supplies-the-entire-numerical-window-and-the-clipping-entry (next (nth 0 clips)))
   ts-sc-clipping-is-a-projection-store
   (:instance ts-mc-entry-to-clear-or-clip-establishes-the-full-write-window (n 8) (pc (1+ pc)) (column 0) (pins clips)
       (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))
   (:instance ts-mc-the-eight-clock-end-state-is-aligned-for-any-next-pin (pc (1+ pc)) (column 0) (pins clips) (q next)
       (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))
   (:instance ts-sc-any-short-projection-instruction-retains-both-safe-divider-flags (pc (1+ pc)) (column 0) (pins clips) (q next)
       (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))
   (:instance ts-sc-clip-finish-starts-the-next-division-or-the-residual
     (env (ts-qn-env next (ts-pr-finish-row read hold issue digits terminal held store clips prior)))))
  :in-theory (union-theories '(ts-sc-live-row ts-pr-scale-row-p ts-pr-finish-row ts-sc-clip-start-env ts-ds-domain
     (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-sc-live-record (pc record prior)
 (ts-pr-record-call ts-sc-live-row (pc) record prior))
(defun ts-sc-live-rows (n pc records prior)
 (if (zp n) (endp records)
  (and (consp records) (ts-sc-live-record pc (car records) prior)
       (ts-sc-live-rows (1- n) pc (cdr records) (ts-pr-run-record (car records) prior)))))
(defun ts-sc-pin (records next) (if (consp records) (nth 0 (car records)) next))
(local (defthmd ts-sc-domain-row
 (implies (and (ts-ds-domain pc 0 ell pos limit) (unsigned-byte-p 6 row))
   (ts-ds-domain pc row ell pos limit))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-domain) (theory 'minimal-theory))))))
(local (defthmd ts-sc-live-head
 (implies (and (posp n) (ts-sc-live-rows n pc records prior))
   (and (consp records) (ts-sc-live-record pc (car records) prior)
        (ts-sc-live-rows (1- n) pc (cdr records) (ts-pr-run-record (car records) prior))))
 :hints (("Goal" :expand ((ts-sc-live-rows n pc records prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory))))))
(local (defthmd ts-sc-row-record
 (implies (and (ts-ds-domain pc row ell pos limit) (ts-sc-live-record pc rec prior)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env (nth 0 rec) prior)))
    (and (ts-pr-record-p pc row rec prior)
         (ts-sc-row-entry pc (1+ row) ell pos limit (ts-qn-env next (ts-pr-run-record rec prior)))))
 :hints (("Goal" :use ((:instance ts-sc-one-reached-scaling-row-determines-the-division-clip-and-successor
      (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec)) (digits (nth 3 rec)) (terminal (nth 4 rec))
      (held (nth 5 rec)) (store (nth 6 rec)) (clips (nth 7 rec))))
   :in-theory (union-theories '(ts-pr-run-record ts-pr-record-p ts-sc-live-record) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-sc-induct (n row records prior)
 (if (zp n) (list row records prior)
   (ts-sc-induct (1- n) (1+ row) (cdr records) (ts-pr-run-record (car records) prior)))))
(local (defthmd ts-sc-one-scale-supplies-its-write-and-the-next-entry
 (implies (and (ts-ds-domain pc 0 ell pos limit) (posp n) (natp row) (<= (+ n row) 64)
       (ts-sc-live-rows n pc records prior)
       (ts-sc-row-entry pc row ell pos limit (ts-qn-env (ts-sc-pin records next) prior)))
    (and (ts-pr-record-p pc row (car records) prior)
         (ts-sc-row-entry pc (1+ row) ell pos limit (ts-qn-env (ts-sc-pin (cdr records) next) (ts-pr-run-record (car records) prior)))))
 :hints (("Goal" :use (ts-sc-range ts-sc-domain-row ts-sc-live-head
      (:instance ts-sc-row-record (rec (car records)) (next (ts-sc-pin (cdr records) next))))
   :in-theory (union-theories '(ts-sc-row-entry ts-sc-pin) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sc-a-single-reached-division-controls-all-remaining-scaling-rows
 (implies (and (ts-ds-domain pc 0 ell pos limit) (natp n) (natp row) (<= (+ n row) 64)
       (ts-sc-live-rows n pc records prior) (ts-sc-row-entry pc row ell pos limit (ts-qn-env (ts-sc-pin records next) prior)))
    (and (ts-pr-complete-p n row pc records prior)
         (ts-sc-row-entry pc (+ n row) ell pos limit (ts-qn-env next (ts-pr-after n records prior)))))
 :hints (("Goal" :induct (ts-sc-induct n row records prior)
      :in-theory (union-theories '((:induction ts-sc-induct) zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-sc-one-scale-supplies-its-write-and-the-next-entry ts-sc-range ts-sc-live-head)
      :expand ((:free (n row) (ts-pr-complete-p n row pc records prior)) (:free (n) (ts-pr-after n records prior)))
      :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-pr-complete-p ts-pr-after ts-sc-pin ts-sc-live-rows endp natp zp
       (:e zp) acl2::unicity-of-0 fix (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-sc-every-trained-scaling-row-and-the-residual-entry-follow-from-one-division-entry
 (let ((env (ts-qn-env next (ts-pr-after 64 records prior))))
  (implies (and (ts-ds-domain pc 0 ell pos limit) (ts-sc-live-rows 64 pc records prior)
       (ts-ds-aligned-p pc 0 0 ell pos limit (ts-qn-env (ts-sc-pin records next) prior)))
    (and (ts-pr-complete-p 64 0 pc records prior) (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit env)
       (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env))))
 :hints (("Goal" :use ((:instance ts-sc-a-single-reached-division-controls-all-remaining-scaling-rows (n 64) (row 0)))
   :in-theory (union-theories '(ts-sc-row-entry ts-pc-aligned-p ts-pc-coordinate (:e natp) (:e <) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sc-first-division
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
       (equal (ts-body-state env) (list 1 0 pc 0 0 0 0 ell pos limit))
       (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env) (ts-div-safe-flags-p env))
  (and (ts-ds-domain pc 0 ell pos limit) (ts-ds-aligned-p pc 0 0 ell pos limit env)))
 :hints (("Goal" :in-theory (union-theories '(ts-ds-domain ts-ds-aligned-p ts-ds-coordinate ts-mc-site-p (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-sc-the-two-fitted-projections-match-the-complete-trained-model-block-and-reach-the-residual
 (let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (division-entry (ts-qn-env (ts-sc-pin scales next) products))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-div-safe-flags-p division-entry) (ts-sc-live-rows 64 pc scales products))
   (and (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)
        (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit (ts-qn-env next after))
        (ts-iter-agrees-p nil (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after)))))
 :hints (("Goal" :use ((:instance ts-cl-one-clear-entry-initializes-all-rows-and-establishes-the-matrix-entry
           (chunks clears) (next (ts-ms-row-pin rows (ts-sc-pin scales next))))
     (:instance ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock (next (ts-sc-pin scales next)) (prior (ts-sscan-finish 64 clears prior)))
     (:instance ts-sc-first-division (env (ts-qn-env (ts-sc-pin scales next) (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior)))))
     (:instance ts-sc-every-trained-scaling-row-and-the-residual-entry-follow-from-one-division-entry
           (records scales) (prior (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior))))
     (:instance ts-cl-both-original-output-projections-from-one-entry-before-clearing (next (ts-sc-pin scales next))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
