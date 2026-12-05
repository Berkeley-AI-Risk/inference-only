; Match the complete fitted layer's cache update to the executable reference.
(in-package "SV")
(include-book "fitted-trained-attention-cache-retention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-kframe-body-pc
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
  (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal))
  (theory 'minimal-theory))))))



(local (defthmd ts-kframe-output-coordinate-is-after-copy
 (implies (member-equal pc '(55 86))
  (let ((site (nth 2 (ts-outwalk-coordinate pc i ell pos limit))))
    (and (natp site) (<= 53 site) (<= site 88))))
 :hints (("Goal" :in-theory (e/d (ts-outwalk-coordinate ts-outwalk-site ts-outwalk-end ts-outwalk-mac-end)
      (ts-outwalk-age ts-outwalk-row ts-outwalk-column mod))))))

(local (defthmd ts-kframe-output-live-pcs
 (implies (and (member-equal pc '(55 86)) (ts-ds-domain pc 0 ell pos limit)
               (ts-resreg-state-p (ts-outwalk-coordinate pc 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p (ts-outwalk-end pc) pins prior))
  (ts-kframe-interval-p 53 88 (ts-outwalk-end pc) pins prior))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n (ts-outwalk-end pc)) (i (ts-kframe-interval-p-witness 53 88 (ts-outwalk-end pc) pins prior)))
    (:instance ts-outwalk-one-projection-entry-determines-every-fitted-cursor-and-live-register-until-the-residual
      (n (ts-kframe-interval-p-witness 53 88 (ts-outwalk-end pc) pins prior)))
    (:instance ts-kframe-output-coordinate-is-after-copy
      (i (ts-kframe-interval-p-witness 53 88 (ts-outwalk-end pc) pins prior)))
    (:instance ts-kframe-body-pc
      (env (ts-mp-env-at (ts-kframe-interval-p-witness 53 88 (ts-outwalk-end pc) pins prior) pins prior))))
  :cases ((equal pc 55))
  :in-theory (union-theories '(ts-kframe-interval-p ts-resreg-state-p ts-mp-env-at member-equal car-cons cdr-cons
     (:e ts-outwalk-end) (:e natp) (:e equal) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-each-trained-output-projection-preserves-every-cache-word
 (implies (and (member-equal pc '(55 86)) (ts-ds-domain pc 0 layer pos limit) (booleanp v)
               (ts-resreg-state-p (ts-outwalk-coordinate pc 0 layer pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p (ts-outwalk-end pc) pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at (ts-outwalk-end pc) pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :cases ((equal pc 55)) :use ((:instance ts-kframe-output-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo 53) (hi 88) (n (ts-outwalk-end pc))))
  :in-theory (union-theories '(member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr)
     (:e ts-outwalk-end) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kframe-residual-coordinate-is-after-copy
 (implies (and (member-equal pc '(57 88)) (natp i) (< i 1024))
  (let ((site (nth 2 (ts-resrow-coordinate pc i ell pos limit))))
    (and (natp site) (<= 57 site) (<= site 89))))
 :hints (("Goal" :in-theory (e/d (ts-resrow-coordinate ts-resrow-pc ts-pc-coordinate natp)
      (logbitp logtail loghead))))))

(local (defthmd ts-kframe-residual-live-pcs
 (implies (and (ts-resrow-domain pc ell pos limit)
               (ts-resreg-state-p (ts-resrow-coordinate pc 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 1024 pins prior))
   (ts-kframe-interval-p 57 89 1024 pins prior))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n 1024) (i (ts-kframe-interval-p-witness 57 89 1024 pins prior)))
    (:instance ts-resrow-one-residual-entry-determines-all-1024-physical-cursors-and-live-registers
      (n (ts-kframe-interval-p-witness 57 89 1024 pins prior)))
    (:instance ts-kframe-residual-coordinate-is-after-copy
      (i (ts-kframe-interval-p-witness 57 89 1024 pins prior)))
    (:instance ts-kframe-body-pc (env (ts-mp-env-at (ts-kframe-interval-p-witness 57 89 1024 pins prior) pins prior))))
  :in-theory (union-theories '(ts-resrow-domain ts-kframe-interval-p ts-resreg-state-p ts-mp-env-at (:e natp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-each-trained-residual-sweep-preserves-every-cache-word
 (implies (and (ts-resrow-domain pc layer pos limit) (booleanp v)
               (ts-resreg-state-p (ts-resrow-coordinate pc 0 layer pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 1024 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 1024 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-residual-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo 57) (hi 89) (n 1024)))
  :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-kframe-one-clock-preserves-every-cache-word
 (implies (and (ts-qn-bits-p p) (booleanp v)
      (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
    (equal (ts-kbus-original v head col inner cache-layer (ts-row-state-after prior p))
           (ts-kbus-original v head col inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
              (n 1) (ell cache-layer) (pins (list p))))
   :expand ((ts-kpage-span-p v 1 (list p) prior) (ts-kpage-span-p v 0 (list p) prior)
            (ts-mp-state-at 1 (list p) prior) (ts-mp-state-at 0 (list p) prior)
            (ts-mp-env-at 0 (list p) prior))
   :in-theory (union-theories '(nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp)
                    (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-factor-clock
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-qn-bits-p p)
      (ts-factor-clock-p pc age (ts-qn-env p prior)) (booleanp v))
 (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-row-state-after prior p))
        (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-kframe-one-clock-preserves-every-cache-word (head cache-head) (col cache-col) (inner cache-inner)))
   :in-theory (union-theories '(ts-factor-clock-p ts-kpage-away-p member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(local (defun ts-khold-gate-count (n) (if (zp n) 0 (1+ (ts-khold-gate-count (1- n))))))

(local (defthmd ts-khold-gate-clock-bound
 (implies (and (posp n) (<= n 8)) (and (natp (1- n)) (unsigned-byte-p 7 (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))

(local (defthmd ts-khold-gate-short-instruction
 (implies (and (natp n) (<= n 8) (member-equal pc *ts-ff-frame-pcs*)
       (or (ts-fc-window-p n pc row pins prior) (ts-fw-slot-p n pc row pins prior)) (booleanp v))
      (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at n pins prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-khold-gate-count n)
   :in-theory (union-theories '((:induction ts-khold-gate-count) ts-fc-window-p ts-fw-slot-p ts-mp-state-at natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-khold-gate-clock-bound (:instance ts-khold-gate-factor-clock
      (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-fw-slot-p n pc row pins prior) (ts-fc-window-p n pc row pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-gw-clock-p ts-mp-env-at posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-khold-gate-clears
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fc-clear-rows-p n pc row clears prior) (booleanp v))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-sscan-finish n clears prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-fc-clear-rows-p n pc row clears prior)
    :in-theory (union-theories '((:induction ts-fc-clear-rows-p) ts-fc-clear-rows-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-khold-gate-short-instruction (pins (car clears)) (n 8)))
    :in-theory (union-theories '(ts-fc-clear-rows-p ts-sscan-finish zp (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-columns
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fq-run-p n pc ell row col chunks prior) (booleanp v))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-sscan-finish n chunks prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-fq-run-p n pc ell row col chunks prior)
    :in-theory (union-theories '((:induction ts-fq-run-p) ts-fq-run-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-khold-gate-short-instruction (pins (car chunks)) (n 8)))
    :in-theory (union-theories '(ts-fq-run-p ts-sscan-finish zp (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-rows
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fm-rows-p n row pc ell rows prior) (booleanp v))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-fm-after n rows prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-fm-rows-p n row pc ell rows prior)
    :in-theory (union-theories '((:induction ts-fm-rows-p) ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-khold-gate-columns (chunks (car rows)) (n 64) (col 0)))
    :in-theory (union-theories '(ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-divider
 (implies (and (member-equal pc '(69 73)) (ts-pr-division-rows-hold-p pc pins prior)
               (booleanp v))
     (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-row-replay pins prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-pr-division-rows-hold-p endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-kframe-one-clock-preserves-every-cache-word (p (car pins)) (head cache-head) (col cache-col) (inner cache-inner)))
    :in-theory (union-theories '(ts-row-replay ts-pr-division-rows-hold-p ts-qn-env ts-kpage-away-p endp
       member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-finish-row
 (implies (and (ts-ff-scale-scale-row-p pc row read hold issue digits terminal held store clips prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-pr-finish-row read hold issue digits terminal held store clips prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-khold-gate-divider (pins (ts-pr-division-pins read hold issue digits terminal held store)))
      (:instance ts-khold-gate-short-instruction (n 8) (pc (1+ pc)) (pins clips)
          (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior))))
   :cases ((equal pc 69)) :in-theory (union-theories '(ts-ff-scale-scale-row-p ts-pr-finish-row member-equal
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-scale-record-after
 (implies (and (ts-ff-scale-record-p pc row rec prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-pr-run-record rec prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-khold-gate-finish-row (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec))
      (digits (nth 3 rec)) (terminal (nth 4 rec)) (held (nth 5 rec)) (store (nth 6 rec)) (clips (nth 7 rec))))
    :in-theory (union-theories '(ts-ff-scale-record-p ts-pr-run-record) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-scaled-rows
 (implies (and (ts-ff-scaling-p n row pc records prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-pr-after n records prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-ff-scaling-p n row pc records prior) :in-theory (union-theories '((:induction ts-ff-scaling-p)
      ts-ff-scaling-p ts-pr-after ts-khold-gate-scale-record-after zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-khold-gate-scale-record-after (pc (1+ pc)) (rec (car records))))
      :in-theory (union-theories '(ts-ff-scaling-p ts-pr-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-one-projection
 (implies (and (ts-ff-project-p pc ell clears rows scales prior) (booleanp v))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-ff-project-after clears rows scales prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :cases ((equal pc 68))
   :use ((:instance ts-khold-gate-clears (pc (ts-fm-clear-pc pc)) (n 172) (row 0))
         (:instance ts-khold-gate-rows (n 172) (row 0) (prior (ts-sscan-finish 172 clears prior)))
         (:instance ts-khold-gate-scaled-rows (n 172) (row 0) (records scales) (prior (ts-ff-products clears rows prior))))
   :in-theory (union-theories '(ts-ff-project-p ts-ff-project-after ts-ff-products ts-fm-clear-pc member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-khold-gate-one-pass
 (implies (and (ts-ff-pass-p pc ell rec prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-ff-pass-after rec prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-khold-gate-one-projection (clears (nth 0 rec)) (rows (nth 1 rec)) (scales (nth 2 rec))))
  :in-theory (union-theories '(ts-ff-pass-p ts-ff-pass-after) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-both-trained-gate-projections-preserve-every-cache-word
 (implies (and (ts-ff-both-passes-p ell w1 w3 prior) (booleanp v))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-ff-after-both w1 w3 prior)) (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use ((:instance ts-khold-gate-one-pass (pc 68) (rec w1))
   (:instance ts-khold-gate-one-pass (pc 72) (rec w3) (prior (ts-ff-pass-after w1 prior))))
   :in-theory (union-theories '(ts-ff-both-passes-p ts-ff-after-both) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-kframe-activation-pcs-check
 (let ((i (loghead 8 i)))
   (implies (< i 192) (and (natp (ts-fk-pc i)) (<= 75 (ts-fk-pc i)) (<= (ts-fk-pc i) 83))))
 :rule-classes nil))

(local (defthmd ts-kframe-activation-pcs
 (implies (and (natp i) (< i 192))
     (and (natp (ts-fk-pc i)) (<= 75 (ts-fk-pc i)) (<= (ts-fk-pc i) 83)))
 :hints (("Goal" :use (ts-kframe-activation-pcs-check)
   :in-theory (union-theories '(natp unsigned-byte-p integer-range-p acl2::loghead-identity (:e expt) (:e <))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-one-activation-row-pcs
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
   (ts-kframe-interval-p 75 83 192 pins prior))
 :hints (("Goal" :use (
    ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
    (:instance ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule
      (i (ts-kframe-interval-p-witness 75 83 192 pins prior)))
    (:instance ts-kframe-activation-pcs (i (ts-kframe-interval-p-witness 75 83 192 pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-factor-clock-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-one-activation-row-holds-the-cache
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (booleanp v))
  (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 192 pins prior))
         (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use (ts-kframe-one-activation-row-pcs
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (head cache-head) (col cache-col) (inner cache-inner) (ell cache-layer) (lo 75) (hi 83) (n 192)))
  :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-fi-row-induct (n row pins prior)
 (if (zp n) (list row pins prior) (ts-fi-row-induct (1- n) (1+ row) (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)))))

(local (defthmd ts-fi-row-arithmetic
 (implies (and (natp row) (posp n) (<= (+ row n) 172))
    (and (natp (1- n)) (natp (1+ row)) (< row 172) (unsigned-byte-p 8 row) (unsigned-byte-p 9 row)
      (<= (+ (1+ row) (1- n)) 172) (equal (+ (1+ row) (1- n)) (+ row n))
      (natp (* 192 (1- n))) (natp (* 192 n)) (<= 192 (* 192 n))
      (equal (+ 192 (* 192 (1- n))) (* 192 n))
      (implies (< 1 n) (and (< row 171) (< (1+ row) 172) (unsigned-byte-p 8 (1+ row))))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-fi-next-position-in-the-input-list
 (and (equal (ts-mp-env-at 0 (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)) (ts-mp-env-at 192 pins prior))
      (equal (ts-mp-state-at 0 pins prior) prior))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0) (k 192)))
      :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e natp) (:e zp) (:e equal) (:e binary-+)) (theory 'minimal-theory))))))

(local (defthmd ts-fi-entry-gives-one-row
 (implies (and (posp n) (ts-fi-entry-p row ell pos limit pins prior) (ts-fz-inputs-p n row ram tape prior))
      (ts-fo-entry-p row ell pos limit pins ram tape prior))
 :hints (("Goal" :expand ((ts-fz-inputs-p n row ram tape prior)) :in-theory (e/d (ts-fo-entry-p ts-fi-entry-p posp zp)
         (ts-fz-inputs-p ts-fy-entry-p ts-fk-start-p ts-rms-ss ts-mp-env-at svex-eval)) :do-not-induct t))))

(local (defthmd ts-fi-next-entry
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (< row 171))
   (ts-fi-entry-p (1+ row) ell pos limit (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use (ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch)
   :in-theory (e/d (ts-fi-entry-p ts-fo-entry-p ts-fk-start-p ts-fk-site-p ts-fk-aligned-p ts-fk-coordinate ts-fi-next-position-in-the-input-list
             unsigned-byte-p integer-range-p)
       (ts-fy-entry-p ts-rms-ss ts-mp-env-at ts-mp-state-at nthcdr svex-eval ts-body-state ts-iter-agrees-p ts-div-safe-flags-p ts-exp-matches-p
        ts-nc-live-window-p ts-fk-pc ts-fk-age (:e ts-rms-ss))) :do-not-induct t))))

(local (defthmd ts-fi-one-later-pair
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
     (unsigned-byte-p 9 later) (not (equal row later)) (ts-fy-entry-p later ram tape prior))
   (ts-fy-entry-p later ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history (gatep t) (probe later))
     (:instance ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history (gatep nil) (probe later)))
   :in-theory (union-theories '(ts-fy-entry-p ts-fs-initial-p (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fi-index-bounds
 (implies (and (natp n) (not (zp n)) (natp base) (< row base) (<= (+ base n) 172))
  (and (unsigned-byte-p 9 base) (not (equal row base)) (< row (1+ base)) (natp (1+ base))
       (natp (1- n)) (equal (+ (1+ base) (1- n)) (+ base n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp zp)))))

(local (defthmd ts-fi-preserve-later-inputs
 (implies (and (natp n) (natp base) (< row base) (<= (+ base n) 172)
   (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (ts-fz-inputs-p n base ram tape prior))
  (ts-fz-inputs-p n base ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :induct (ts-fz-inputs-p n base ram tape prior)
         :in-theory (union-theories '((:induction ts-fz-inputs-p) ts-fz-inputs-p) (theory 'minimal-theory)))
     ("Subgoal *1/2" :use (ts-fi-index-bounds (:instance ts-fi-one-later-pair (later base)))
         :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fi-one-reached-row
 (implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
    (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
         (ts-fz-row-p row (ts-fb-row-record pins) prior)
         (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))))
 :hints (("Goal" :use (ts-fi-row-arithmetic ts-fi-entry-gives-one-row
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 192 n)) (i 192))
       ts-fb-one-reached-row-establishes-every-control-condition-in-the-trained-arithmetic-proof
       ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch)
   :in-theory (union-theories '(ts-fi-range-p (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fi-next-range
 (implies (and (ts-fi-range-p n row ell pos limit pins ram tape prior) (< 1 n))
    (ts-fi-range-p (1- n) (1+ row) ell pos limit (nthcdr 192 pins) ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use (ts-fi-row-arithmetic ts-fi-next-entry ts-fi-one-reached-row
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 192) (n (* 192 (1- n))))
       (:instance ts-fi-preserve-later-inputs (base (1+ row)) (n (1- n))))
   :expand ((ts-fz-inputs-p n row ram tape prior))
   :in-theory (union-theories '(ts-fi-range-p natp posp zp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fi-range-arithmetic
 (implies (ts-fi-range-p n row ell pos limit pins ram tape prior)
   (and (posp n) (implies (not (equal n 1))
     (and (< 1 n) (not (zp n)) (natp (* 192 (1- n))) (equal (+ 192 (* 192 (1- n))) (* 192 n))
       (equal (+ -1 (1+ row) (1- n)) (+ -1 row n))))))
 :hints (("Goal" :in-theory (e/d (ts-fi-range-p posp natp zp)
    (ts-fi-entry-p ts-nc-live-window-p ts-fz-inputs-p))))))

(defthmd ts-kframe-the-trained-activation-sweep-preserves-every-cache-word
 (implies (and (ts-fi-range-p n row ell pos limit pins ram tape prior) (booleanp v))
  (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at (* 192 n) pins prior))
         (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :induct (ts-fi-row-induct n row pins prior)
     :in-theory (union-theories '((:induction ts-fi-row-induct) zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal n 1)) :use (ts-fi-next-range ts-fi-range-arithmetic ts-fi-one-reached-row
       ts-kframe-one-activation-row-holds-the-cache
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (j (* 192 (1- n))) (k 192)))
    :in-theory (union-theories '((:e natp) (:e equal) (:e binary-*) zp posp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ts-fi-range-arithmetic
    :in-theory (union-theories '(posp zp) (theory 'minimal-theory)))))


(local (defthmd ts-kframe-layerend-coordinate-has-no-copy
 (implies (and (natp i) (< i 98304))
  (let ((pc (nth 2 (ts-layerend-coordinate i ell pos limit))))
   (and (natp pc) (<= 84 pc) (<= pc 89))))
 :hints (("Goal" :in-theory (e/d (ts-layerend-coordinate ts-outwalk-coordinate ts-outwalk-site
    ts-outwalk-end ts-outwalk-mac-end ts-resrow-coordinate ts-resrow-pc ts-pc-coordinate natp)
   (ts-outwalk-age ts-outwalk-row ts-outwalk-column loghead logtail logbitp mod))))))

(local (defthmd ts-kframe-layerend-live-pcs
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 98304 pins prior))
   (ts-kframe-interval-p 84 89 98304 pins prior))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n 98304) (i (ts-kframe-interval-p-witness 84 89 98304 pins prior)))
    (:instance ts-layerend-one-entry-determines-both-engines-through-the-complete-projection-and-residual
      (n (ts-kframe-interval-p-witness 84 89 98304 pins prior)))
    (:instance ts-kframe-layerend-coordinate-has-no-copy
      (i (ts-kframe-interval-p-witness 84 89 98304 pins prior)))
    (:instance ts-kframe-body-pc (env (ts-mp-env-at (ts-kframe-interval-p-witness 84 89 98304 pins prior) pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-tailroot-state-p ts-mp-env-at (:e natp) (:e equal))
                (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-last-projection-and-residual-clocks-preserve-every-cache-word
 (implies (and (ts-midrms-domain 59 layer pos limit) (booleanp v)
               (ts-tailroot-state-p (ts-layerend-coordinate 0 layer pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 98304 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 98304 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-layerend-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
       (lo 84) (hi 89) (n 98304)))
  :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-kframe-feedforward-gain-sweep-entry
 (let ((after (ts-mp-state-at 656 pins prior)))
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
               (ts-ref-x-ram-agrees-p prior ram tape)
               (unsigned-byte-p 48 (ts-ff-frame-sum prior))
               (ts-nc-live-window-p 656 pins prior))
  (ts-midall-entry-p 63 0 ell pos limit ram tape (nthcdr 656 pins) after)))
 :hints (("Goal" :use (
   (:instance ts-midrms-the-square-sum-and-root-deliver-the-first-gain-entry-with-its-actual-engines-flags-and-lookup (pc 59))
   (:instance ts-midhist-the-contiguous-656-clock-prefix-delivers-the-original-trained-activation-vector-and-rms-divisor (pc 59))
   (:instance ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear (pc 59))
   (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pc 59)))
  :in-theory (union-theories '(ts-sumlatch-run-p ts-midall-entry-p ts-midslot-entry-p ts-midall-at ts-ff-frame-aux-p (:e natp) (:e <)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-10384-clock-feedforward-normalizer-preserves-every-cache-word
 (implies (and (ts-midrms-domain 59 layer pos limit) (booleanp v)
               (ts-midrms-aligned-p 59 0 layer pos limit (nth 0 pins) prior)
               (ts-ref-x-ram-agrees-p prior ram tape)
               (unsigned-byte-p 48 (ts-ff-frame-sum prior))
               (ts-nc-live-window-p 10384 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 10384 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (
    (:instance ts-kframe-feedforward-gain-sweep-entry (ell layer))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 656) (n 9728))
    (:instance ts-kframe-the-square-sum-and-root-sweep-preserves-every-cache-word (pc 59))
    (:instance ts-kframe-all-trained-gain-rows-preserve-every-cache-word
        (base 63) (row 0) (n 64) (pins (nthcdr 656 pins)) (prior (ts-mp-state-at 656 pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 656) (j 9728)))
  :in-theory (union-theories '((:e natp) (:e binary-+) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-layerend-boundaries
 (and (equal (ts-outwalk-coordinate 86 97280 ell pos limit) (ts-resrow-coordinate 88 0 ell pos limit))
      (equal (ts-layerend-coordinate 98304 ell pos limit) (ts-pc-coordinate 89 8 63 ell pos limit))
      (equal (ts-layerend-coordinate 0 ell pos limit) (ts-mc-coordinate 84 0 0 0 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-outwalk-coordinate ts-resrow-coordinate ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
       ts-layerend-coordinate ts-mc-coordinate (:e ts-outwalk-site) (:e ts-outwalk-age) (:e ts-outwalk-row) (:e ts-outwalk-column)
       (:e ts-resrow-pc) (:e member-equal) (:e loghead) (:e logtail) (:e binary-+) (:e unary--) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lready-last-projection-input-entry
 (implies (and (ts-midrms-domain 59 ell pos limit)
               (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env p prior)) (ts-fp-safe-p prior))
   (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) p prior))
 :hints (("Goal" :use (ts-layerend-boundaries (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p p)))
   :in-theory (union-theories '(ts-tailroot-state-p ts-mc-aligned-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailgate-activation-entry
 (implies (and (ts-fk-site-p 0 ell pos limit)
       (ts-matrix-aligned-p 75 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-exp-matches-p (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (ts-fi-entry-p 0 ell pos limit pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-fi-entry-p ts-fk-start-p ts-fk-aligned-p ts-fk-coordinate ts-matrix-aligned-p ts-matrix-coordinate
       ts-ff-frame-aux-p ts-mp-env-at ts-ff-frame-the-sum-operand-reads-only-the-starting-register
       ts-fp-the-safe-flag-predicate-reads-only-prior-registers (:e ts-fk-age) (:e ts-fk-pc)
       (:e zp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailgate-sites
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (natp ell) (ts-matrix-site-p 68 0 0 ell pos limit) (ts-fk-site-p 0 ell pos limit)))
 :hints (("Goal" :in-theory (enable ts-midrms-domain ts-matrix-site-p ts-matrix-columns ts-matrix-row-count ts-fk-site-p unsigned-byte-p integer-range-p)))))

(local (defthmd ts-tailgate-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 32 plan) (append (take 28 plan) (acl2::tp-rms :fn :x 64 ell pos)))))))

(local (defthmd ts-tailgate-layer-cuts
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-midframe-program 63 ell pos (ts-fj-layer-state 28 ell pos ram tape) tape) (ts-fj-layer-state 32 ell pos ram tape)))
 :hints (("Goal" :in-theory (e/d (ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-tailgate-plan-cuts
      acl2::s14-splitting-a-reference-plan-preserves-execution)
       (acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))

(local (defthmd ts-tailgate-projection-domains
 (implies (ts-midrms-domain 59 ell pos limit)
   (and (ts-ds-domain 55 0 ell pos limit) (ts-resrow-domain 57 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-ds-domain ts-resrow-domain ts-pc-site-p
       (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))))


(defthmd ts-kframe-the-gate-projections-through-activation-preserve-the-cache
 (let ((input (ts-fj-layer-state 32 ell pos ram tape)))
  (implies (and (booleanp v) (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 258688 pins prior)
       (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
       (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior)
       (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 258688 pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior))))
 :hints (("Goal" :use (ts-tailgate-sites
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 258688) (i 225664))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 225664) (n 33024))
     ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
     ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear
     (:instance ts-tailgate-activation-entry (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior)))
     (:instance ts-ff-the-two-trained-projections-supply-the-complete-activation-input-and-original-residual
       (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))))
     (:instance ts-kframe-both-trained-gate-projections-preserve-every-cache-word
       (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))))
     (:instance ts-kframe-the-trained-activation-sweep-preserves-every-cache-word
       (row 0) (n 172)
       (ram (ts-fj-layer-state 38 ell pos ram tape)) (pins (nthcdr 225664 pins)) (prior (ts-mp-state-at 225664 pins prior))))
   :in-theory (union-theories '(ts-fi-range-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e posp) (:e binary-*) (:e <) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kframe-the-feedforward-normalizer-through-activation-preserves-the-cache
 (implies (and (booleanp v) (ts-midrms-domain 59 ell pos limit) (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 pins) prior)
       (ts-nc-live-window-p 269072 pins prior) (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 28 ell pos ram tape) tape)
       (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 269072 pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use (ts-tailgate-layer-cuts
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 656))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 10384))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 258688))
      (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations
         (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear (pc 59))
      (:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual
          (pc 59) (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-kframe-the-10384-clock-feedforward-normalizer-preserves-every-cache-word
           (layer ell) (ell cache-layer) (head cache-head) (col cache-col) (inner cache-inner)
           (ram (ts-fj-layer-state 28 ell pos ram tape)))
      (:instance ts-kframe-the-gate-projections-through-activation-preserve-the-cache
          (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior))))
   :in-theory (union-theories '(ts-sumlatch-run-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e <) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kframe-the-attention-residual-through-activation-preserves-the-cache
 (implies (and (booleanp v) (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 270096 pins prior)
     (ts-resreg-state-p (ts-resrow-coordinate 57 0 ell pos limit) (nth 0 pins) prior)
     (ts-ref-x-ram-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape)
     (ts-pv-output-agrees-p prior (ts-fj-layer-state 27 ell pos ram tape) tape))
   (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 270096 pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior)))
 :hints (("Goal" :use (ts-tailgate-projection-domains
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 270096) (i 1024))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 1024) (n 269072))
      (:instance ts-kframe-each-trained-residual-sweep-preserves-every-cache-word
           (layer ell) (ell cache-layer) (head cache-head) (col cache-col) (inner cache-inner) (pc 57))
      ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
      (:instance ts-kframe-the-feedforward-normalizer-through-activation-preserves-the-cache
          (pins (nthcdr 1024 pins)) (prior (ts-mp-state-at 1024 pins prior))))
    :in-theory (union-theories '(ts-resrow-run-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kframe-the-312080-layer-clocks-through-activation-preserve-the-cache
 (let ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (booleanp v) (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 312080 pins prior)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 312080 pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior))))
 :hints (("Goal" :use (ts-tailgate-projection-domains
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 312080) (i 41984))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 41984) (n 270096))
      (:instance ts-kframe-each-trained-output-projection-preserves-every-cache-word
           (layer ell) (ell cache-layer) (head cache-head) (col cache-col) (inner cache-inner) (pc 55))
      (:instance ts-outdat-the-trained-output-projections-reach-the-two-actual-residual-cuts (pc 55))
      (:instance ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span (pc 55) (ram (ts-fj-layer-state 24 ell pos ram tape)))
      (:instance ts-kframe-the-attention-residual-through-activation-preserves-the-cache
         (pins (nthcdr 41984 pins)) (prior (ts-mp-state-at 41984 pins prior))))
   :in-theory (union-theories '(ts-outdat-run-p ts-resrow-before ts-outdat-before ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     (:e ts-outwalk-end) (:e member-equal) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kframe-the-410384-clock-layer-tail-preserves-every-cache-word
 (let* ((before (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (and (booleanp v) (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 410384 pins prior)
                (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior)
                (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape))
    (equal (ts-kbus-original v cache-head cache-col cache-inner cache-layer (ts-mp-state-at 410384 pins prior))
           (ts-kbus-original v cache-head cache-col cache-inner cache-layer prior))))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 410384) (i 312080))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 312080) (n 98304))
    (:instance ts-kframe-the-312080-layer-clocks-through-activation-preserve-the-cache)
    (:instance ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates
       (q (nth 0 (nthcdr 312080 pins))))
    (:instance ts-lready-last-projection-input-entry
      (p (nth 0 (nthcdr 312080 pins))) (prior (ts-mp-state-at 312080 pins prior)))
    (:instance ts-kframe-the-last-projection-and-residual-clocks-preserve-every-cache-word
      (layer ell) (ell cache-layer) (head cache-head) (col cache-col) (inner cache-inner)
      (pins (nthcdr 312080 pins)) (prior (ts-mp-state-at 312080 pins prior))))
   :in-theory (union-theories '(ts-tailgate-output-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-kframe-address-check
 (let* ((ell (loghead 3 ell)) (cache-layer (loghead 3 cache-layer))
        (pos (loghead 7 pos)) (cache-col (loghead 7 cache-col))
        (head (loghead 3 head)) (inner (loghead 3 inner))
        (row (ts-krd-row head inner)) (addr (ts-kport-index cache-layer cache-col row))
        (bank (ts-krd-bank cache-layer)))
  (implies (and (< ell 5) (< cache-layer 5))
    (and (bitp bank) (unsigned-byte-p 14 addr) (unsigned-byte-p 5 row)
         (equal (loghead 5 addr) row)
         (equal row (+ (* 8 (floor head 2)) inner))
         (equal (ts-kwalk-page-p bank addr ell pos)
                (and (equal ell cache-layer) (equal pos cache-col))))))
 :rule-classes nil))

(local (defthmd ts-kframe-address
 (let* ((row (ts-krd-row head inner)) (addr (ts-kport-index cache-layer cache-col row))
        (bank (ts-krd-bank cache-layer)))
  (implies (and (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 3 cache-layer) (< cache-layer 5)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 cache-col)
                (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
    (and (bitp bank) (unsigned-byte-p 14 addr) (unsigned-byte-p 5 row)
         (equal (loghead 5 addr) row)
         (equal row (+ (* 8 (floor head 2)) inner))
         (equal (ts-kwalk-page-p bank addr ell pos)
                (and (equal ell cache-layer) (equal pos cache-col))))))
 :hints (("Goal" :use (ts-kframe-address-check)
    :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-copy-domain
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (unsigned-byte-p 3 ell) (< ell 5) (natp ell)
       (unsigned-byte-p 7 pos) (natp pos)
       (ts-lfront-to-rotation-p ell pos limit pins prior ram tape)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p
      ts-midrms-domain acl2::unsigned-byte-p-forward natp (:e member-equal)) (theory 'minimal-theory))))))

(local (defthmd ts-kpage-loghead-natural
 (natp (loghead 40 x))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead (size 40) (size1 40) (i x)))
   :in-theory (e/d (unsigned-byte-p integer-range-p natp) (loghead))))))

(local (defthmd ts-kframe-copy-word-sized
 (natp (ts-lcache-model-word bank row ell pos ram tape))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-model-word ts-kpage-loghead-natural)
    (theory 'minimal-theory))))))

(local (defthmd ts-kwframe-chunk
 (implies (and (posp n) (natp word))
    (equal (4vec-concat (1- n) (loghead (1- n) word) (4vec-part-select (1- n) 1 word)) (loghead n word)))
 :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
    2vec-p 2vec->val posp natp bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
   (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-kframe-cache-bit-fold-after-copy
 (let* ((row (ts-krd-row head inner))
        (addr (ts-kport-index cache-layer cache-col row))
        (bank (ts-krd-bank cache-layer))
        (word (ts-lcache-model-word (if v :v :k) row ell pos ram tape)))
  (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (booleanp v)
                (unsigned-byte-p 3 cache-layer) (< cache-layer 5) (unsigned-byte-p 7 cache-col)
                (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (natp n) (<= n 16))
  (equal (ts-kbus-source v bank addr n (ts-mp-state-at 109456 pins prior))
   (if (and (equal ell cache-layer) (equal pos cache-col)) (loghead n word)
     (ts-kbus-source v bank addr n (ts-mp-state-at 108944 pins prior))))))
 :hints (("Goal" :induct (ts-kbus-source v (ts-krd-bank cache-layer)
                     (ts-kport-index cache-layer cache-col (ts-krd-row head inner)) n prior)
   :in-theory (union-theories '((:induction ts-kbus-source) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-kframe-address ts-kframe-copy-domain
    (:instance ts-kframe-copy-word-sized (bank (if v :v :k)) (row (ts-krd-row head inner)))
    (:instance ts-kwframe-chunk (word (ts-lcache-model-word (if v :v :k) (ts-krd-row head inner) ell pos ram tape)))
    (:instance ts-lcache-the-layer-copy-writes-the-current-trained-cache-page-and-holds-every-other-cache-bit
      (b (ts-krd-bank cache-layer)) (p (1- n)) (probe (ts-kport-index cache-layer cache-col (ts-krd-row head inner)))))
    :in-theory (union-theories '(ts-kbus-source natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-kbus-source natp zp bitops::loghead-of-0-i (:e zp) (:e equal))
        (theory 'minimal-theory))))))

(defthmd ts-kframe-the-layer-copy-updates-exactly-its-current-layer-and-position-word
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (booleanp v)
               (unsigned-byte-p 3 cache-layer) (< cache-layer 5) (unsigned-byte-p 7 cache-col)
               (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head cache-col inner cache-layer (ts-mp-state-at 109456 pins prior))
   (if (and (equal ell cache-layer) (equal pos cache-col))
     (loghead 16 (ts-rmodel-read (if v :v :k) (ts-krd-row head inner) (ts-fj-layer-state 15 ell pos ram tape) tape))
     (ts-kbus-original v head cache-col inner cache-layer prior))))
 :hints (("Goal" :use ((:instance ts-kframe-cache-bit-fold-after-copy (n 16))
   ts-kframe-copy-domain
   (:instance ts-kframe-the-108944-trained-layer-clocks-before-cache-copy-preserve-every-cache-word
      (layer ell) (ell cache-layer) (col cache-col)))
    :in-theory (union-theories '(ts-kbus-original ts-lcache-model-word bitops::loghead-of-loghead-1
         (:e natp) (:e nfix) (:e <))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-lcache-geometry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp ell) (natp pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rwalk-domain
     acl2::unsigned-byte-p-forward natp (:e member-equal) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lfront-clock-lengths
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (ts-midrms-domain 59 ell pos limit)
       (natp (ts-awalk-span pos)) (natp (ts-scale-span pos)) (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))
       (natp (ts-lprob-layer-span pos)) (natp (ts-latt-clock-span pos)) (natp (ts-lfront-output-clock pos)) (natp (ts-lfront-layer-clock pos))
       (<= (+ (ts-awalk-span pos) (ts-scale-span pos)) (ts-lprob-layer-span pos))
       (<= (ts-lprob-layer-span pos) (ts-latt-clock-span pos))
       (<= (ts-awalk-span pos) (ts-latt-clock-span pos)) (<= (+ (ts-awalk-span pos) (ts-scale-span pos)) (ts-latt-clock-span pos))
       (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :use (ts-lcache-geometry)
  :in-theory (e/d (ts-lfront-output-clock ts-lfront-layer-clock ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span
       ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span ts-rwalk-domain ts-midrms-domain natp unsigned-byte-p integer-range-p)
       (ts-lcache-origin-p))))))

(local (defthmd ts-lfront-reaching-score-entry-supplies-all-attention-conditions
 (let* ((k 109456) (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
   (and (ts-latt-from-score-p ell pos limit tail st entry tape) (ts-latt-reference-sums-zero-p entry tape)
        (ts-ref-x-ram-agrees-p st entry tape))))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
    ts-lcache-the-executable-score-entry-has-initialized-maxima-and-sums
    ts-lcache-the-fitted-score-entry-has-the-executable-query-and-causal-key-words
    ts-lcache-the-fitted-score-entry-has-the-executable-causal-value-words ts-lcache-the-fitted-score-entry-retains-the-executable-residual
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock pos)) (i (ts-lfront-output-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109456) (n (ts-latt-clock-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (ts-awalk-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (+ (ts-awalk-span pos) (ts-scale-span pos))))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (ts-lprob-layer-span pos)))
    (:instance ts-lprob-suffix-first-pin (n 109456)))
  :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-lfront-output-clock
       ts-latt-from-score-p ts-lprob-layer-origin-p ts-lscale-origin-p ts-aslot-entry-p ts-awalk-point
       (:e natp) (:e nfix) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-physical-cache-holds-from-copy-end-through-the-end-of-the-layer
 (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape) (booleanp v))
    (equal (ts-kbus-original v head cache-col inner cache-layer
             (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
           (ts-kbus-original v head cache-col inner cache-layer (ts-mp-state-at 109456 pins prior))))
 :hints (("Goal" :use (
    ts-lfront-clock-lengths ts-lcache-geometry
    ts-lfront-reaching-score-entry-supplies-all-attention-conditions
    ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary
    (:instance ts-kframe-the-complete-fitted-attention-span-preserves-every-cache-word
       (col cache-col) (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
       (ram (ts-lcache-reference-score-entry ell pos ram tape)))
    (:instance ts-kframe-the-410384-clock-layer-tail-preserves-every-cache-word
       (cache-head head) (cache-inner inner)
       (pins (nthcdr (ts-lfront-output-clock pos) pins)) (prior (ts-mp-state-at (ts-lfront-output-clock pos) pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 109456) (j (ts-latt-clock-span pos)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k (ts-lfront-output-clock pos)) (j 410384))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lfront-output-clock pos)) (n 410384))
    (:instance ts-lprob-suffix-first-pin (n (ts-lfront-output-clock pos))))
  :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-lfront-output-clock
      ts-lfront-layer-clock (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-complete-fitted-layer-updates-only-its-current-layer-and-position-word
 (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape) (booleanp v)
               (unsigned-byte-p 3 cache-layer) (< cache-layer 5) (unsigned-byte-p 7 cache-col)
               (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head cache-col inner cache-layer (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
   (if (and (equal ell cache-layer) (equal pos cache-col))
     (loghead 16 (ts-rmodel-read (if v :v :k) (ts-krd-row head inner) (ts-fj-layer-state 15 ell pos ram tape) tape))
     (ts-kbus-original v head cache-col inner cache-layer prior))))
 :hints (("Goal" :use (ts-kframe-physical-cache-holds-from-copy-end-through-the-end-of-the-layer
                     ts-kframe-the-layer-copy-updates-exactly-its-current-layer-and-position-word)
   :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-kframe-reference-layer-cache-recurrence
 (let* ((row (ts-krd-row head inner))
        (new (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape))
        (word (ts-latt-model-cache v head cache-col inner cache-layer new tape))
        (old (ts-latt-model-cache v head cache-col inner cache-layer ram tape))
        (src (ts-rmodel-read (if v :v :k) row (ts-fj-layer-state 15 ell pos ram tape) tape)))
  (implies (and (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos)
                (unsigned-byte-p 3 cache-layer) (< cache-layer 5) (unsigned-byte-p 7 cache-col)
                (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
    (and (equal word (if (and (equal ell cache-layer) (equal pos cache-col)) src old))
         (implies (or (and (equal ell cache-layer) (equal pos cache-col)) (signed-byte-p 16 old))
            (signed-byte-p 16 word)))))
 :hints (("Goal" :use (
   ts-kframe-address
   (:instance acl2::s14-cache-words-are-overwritten-by-a16-or-preserved-through-a-whole-layer
     (acl2::b (if v :vc :kc)) (acl2::q (ts-krd-row head inner)) (acl2::layer cache-layer) (acl2::time cache-col)
     (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
   (:instance acl2::s14-complete-real-cache-copy-address-and-source
     (acl2::b (if v :vc :kc)) (acl2::q (ts-krd-row head inner)) (acl2::layer cache-layer) (acl2::time cache-col)
     (acl2::ell ell) (acl2::pos pos) (acl2::ram (ts-fj-layer-state 15 ell pos ram tape))
     (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-latt-model-cache ts-rmodel-read ts-fj-layer-state acl2::s14-m1-layer-state
       acl2::s14-layer-before-kv acl2::s14-layer-after-kv acl2::s14-cache-bank-p acl2::s14-cache-source-bank
       acl2::unsigned-byte-p-forward unsigned-byte-p integer-range-p natp (:e expt) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defun ts-kframe-computed-address-p (pos progressed cache-layer cache-col head inner)
 (and (unsigned-byte-p 3 cache-layer) (< cache-layer 5)
      (unsigned-byte-p 7 cache-col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner)
      (or (< cache-col pos) (and (equal cache-col pos) (< cache-layer progressed)))))

(defun-sk ts-kframe-cache-prefix-agrees-p (pos progressed prior ram tape)
 (forall (value cache-layer cache-col head inner)
   (implies (and (booleanp value) (ts-kframe-computed-address-p pos progressed cache-layer cache-col head inner))
     (let ((ref (ts-latt-model-cache value head cache-col inner cache-layer ram tape)))
        (and (signed-byte-p 16 ref)
             (equal (ts-kbus-original value head cache-col inner cache-layer prior) (loghead 16 ref))))))
 :rewrite :direct)

(defthmd ts-kframe-the-computed-cache-prefix-supplies-all-earlier-pages-of-the-next-layer
 (implies (and (unsigned-byte-p 3 ell) (< ell 5) (ts-kframe-cache-prefix-agrees-p pos ell prior ram tape))
  (ts-kframe-layer-entry-cache-agrees-p ell pos prior ram tape))
 :hints (("Goal"
  :use ((:instance ts-kframe-cache-prefix-agrees-p-necc (progressed ell) (cache-layer ell)
     (value (mv-nth 0 (ts-kframe-layer-entry-cache-agrees-p-witness ell pos prior ram tape)))
     (head (mv-nth 1 (ts-kframe-layer-entry-cache-agrees-p-witness ell pos prior ram tape)))
     (cache-col (mv-nth 2 (ts-kframe-layer-entry-cache-agrees-p-witness ell pos prior ram tape)))
     (inner (mv-nth 3 (ts-kframe-layer-entry-cache-agrees-p-witness ell pos prior ram tape)))))
  :in-theory (union-theories '(ts-kframe-layer-entry-cache-agrees-p ts-kframe-computed-address-p ts-latt-point-p)
     (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kframe-a-computed-address-either-precedes-the-layer-or-was-just-written
 (implies (and (natp ell) (ts-kframe-computed-address-p pos (1+ ell) cache-layer cache-col head inner))
  (or (ts-kframe-computed-address-p pos ell cache-layer cache-col head inner)
      (and (equal ell cache-layer) (equal pos cache-col))))
 :hints (("Goal" :in-theory (enable ts-kframe-computed-address-p unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-kframe-one-computed-cache-word-agrees-after-the-layer
 (let* ((out (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
        (new (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape))
        (word (ts-latt-model-cache v head cache-col inner cache-layer new tape)))
  (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
                (ts-kframe-cache-prefix-agrees-p pos ell prior ram tape)
                (booleanp v) (ts-kframe-computed-address-p pos (1+ ell) cache-layer cache-col head inner))
     (and (signed-byte-p 16 word)
          (equal (ts-kbus-original v head cache-col inner cache-layer out) (loghead 16 word)))))
 :hints (("Goal" :use (
   ts-kframe-a-computed-address-either-precedes-the-layer-or-was-just-written
   (:instance ts-kframe-cache-prefix-agrees-p-necc (progressed ell) (value v))
   ts-kframe-reference-layer-cache-recurrence ts-kframe-copy-domain
   ts-kframe-the-complete-fitted-layer-updates-only-its-current-layer-and-position-word)
  :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-kframe-computed-address-p)
     (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-complete-trained-layer-extends-the-computed-cache-prefix
 (let* ((out (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
        (new (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
                (ts-kframe-cache-prefix-agrees-p pos ell prior ram tape))
     (ts-kframe-cache-prefix-agrees-p pos (1+ ell) out new tape)))
 :hints (("Goal" :use ((:instance ts-kframe-one-computed-cache-word-agrees-after-the-layer
    (v (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness pos (1+ ell)
      (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior)
      (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape) tape)))
    (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness pos (1+ ell)
      (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior)
      (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape) tape)))
    (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness pos (1+ ell)
      (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior)
      (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape) tape)))
    (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness pos (1+ ell)
      (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior)
      (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape) tape)))
    (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness pos (1+ ell)
      (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior)
      (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape) tape)))))
  :in-theory (union-theories '(ts-kframe-cache-prefix-agrees-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
