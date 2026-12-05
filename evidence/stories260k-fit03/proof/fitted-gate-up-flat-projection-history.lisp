; Derive all 225,664 gate and up projection clocks from one reached clear on the original sampled-machine pin history.
(in-package "SV")
(include-book "fitted-gate-up-projection-entry-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-scale-tick-order
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n))))))
(local (defun ts-scale-tick-induct (n k i)
 (if (or (zp n) (zp i)) k (ts-scale-tick-induct (1- n) (1+ k) (1- i)))))
(local (defthmd ts-scale-tick-at
 (implies (and (natp k) (natp n) (natp i) (< i n))
    (equal (nth i (ts-fb-ticks n k pins)) (nth (+ k i) pins)))
 :hints (("Goal" :induct (ts-scale-tick-induct n k i)
       :expand ((ts-fb-ticks n k pins) (:free (v vs) (nth i (cons v vs))))
       :in-theory (e/d (ts-scale-tick-induct ts-scale-tick-order natp zp) (nth ts-fb-ticks))))))
(local (defthmd ts-scale-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))
(local (defthmd ts-scale-tick-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-scale-tick-range
 (implies (and (natp k) (natp n) (posp i) (<= i n))
    (and (< (1- i) n) (natp (1- i)) (natp (+ k (1- i))) (equal (1+ (+ k (1- i))) (+ k i))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defun ts-scale-count (i) (if (zp i) 0 (1+ (ts-scale-count (1- i))))))
(local (defthmd ts-scale-tick-state
 (implies (and (natp k) (natp n) (natp i) (<= i n))
  (equal (ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k i) pins prior)))
 :hints (("Goal" :induct (ts-scale-count i) :in-theory (union-theories '((:induction ts-scale-count) ts-mp-state-at zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-scale-tick-range)
     :expand ((ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
     :in-theory (union-theories '(ts-scale-tick-at ts-scale-tick-next natp zp posp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp fix acl2::commutativity-of-+ acl2::unicity-of-0 (:e zp))
                                    (theory 'minimal-theory))))))
(local (defthmd ts-scale-tick-env
 (implies (and (natp k) (natp n) (natp i) (< i n))
  (equal (ts-mp-env-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (+ k i) pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-scale-tick-state ts-scale-tick-at ts-mp-env-at natp) (theory 'minimal-theory))))))
(local (defthmd ts-scale-prefix-live
 (implies (and (natp k) (natp n) (natp i) (<= i n) (ts-nc-live-window-p (+ k n) pins prior))
   (ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-scale-count i) :in-theory (union-theories '((:induction ts-scale-count) ts-nc-live-window-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-scale-tick-range
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (+ k (1- i))) (n (+ k n))))
    :expand ((ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
    :in-theory (union-theories '(ts-scale-tick-env ts-scale-tick-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scale-live-interval
 (implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
  (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
  :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ts-clearing-clock-pins-p endp natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-scale-tick-order (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ k n)) (i k)))
    :expand ((ts-fb-ticks n k pins) (:free (p ps) (ts-clearing-clock-pins-p (cons p ps) (ts-mp-state-at k pins prior))))
    :in-theory (union-theories '(ts-scale-tick-next ts-qn-bits-p ts-qn-env ts-mp-env-at car-cons cdr-cons endp natp posp zp (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-fb-ticks ts-clearing-clock-pins-p natp zp (:e zp) (:e endp)) (theory 'minimal-theory))))))


(defun ts-scale-record (pins)
 (list (nth 0 pins) (nth 1 pins) (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins)
       (ts-fb-ticks 60 67 pins) (nth 127 pins) (ts-fb-ticks 8 128 pins)))
(local (defthmd ts-scale-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-scale-divider-input-history
 (equal (ts-pr-division-pins (nth 0 pins) (nth 1 pins) (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins)
       (ts-fb-ticks 60 67 pins) (nth 127 pins)) (ts-fb-ticks 128 0 pins))
 :hints (("Goal" :use ((:instance ts-scale-join (a 60) (b 1) (k 67)) (:instance ts-scale-join (a 63) (b 62) (k 3)))
    :expand ((ts-fb-ticks 128 0 pins) (ts-fb-ticks 127 1 pins) (ts-fb-ticks 126 2 pins)
          (ts-fb-ticks 62 66 pins) (ts-fb-ticks 1 127 pins) (ts-fb-ticks 0 128 pins))
    :in-theory (union-theories '(ts-pr-division-pins ts-qn-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scale-base (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-scale-division-after
  (equal (ts-row-replay (ts-fb-ticks 128 0 pins) prior) (ts-mp-state-at 128 pins prior))
  :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 128)))
    :in-theory (union-theories '(ts-scale-base (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scale-first-env
 (equal (ts-qn-env (nth 0 pins) prior) (ts-mp-env-at 0 pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-scale-base ts-mp-env-at) (theory 'minimal-theory))))))
(local (defthmd ts-scale-clip-entry-env
 (equal (ts-mp-env-at 0 (ts-fb-ticks 8 128 pins) (ts-mp-state-at 128 pins prior)) (ts-mp-env-at 128 pins prior))
 :hints (("Goal" :use ((:instance ts-scale-tick-env (i 0) (n 8) (k 128)))
    :in-theory (union-theories '((:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthm ts-scale-nth-cons
 (implies (natp i) (equal (nth i (cons a xs)) (if (zp i) a (nth (1- i) xs))))
 :hints (("Goal" :expand ((nth i (cons a xs))) :in-theory (enable nth)))))
(defthmd ts-scale-the-136-clock-divider-record-ends-at-its-original-history-state
 (equal (ts-pr-run-record (ts-scale-record pins) prior) (ts-mp-state-at 136 pins prior))
 :hints (("Goal" :use ((:instance ts-scale-tick-state (i 8) (n 8) (k 128)))
  :in-theory (union-theories '(ts-pr-run-record ts-pr-finish-row ts-scale-record ts-scale-divider-input-history ts-scale-division-after
      ts-scale-nth-cons car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e zp) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-scale-division-entry-on-the-flat-history
 (let* ((read (nth 0 pins)) (hold (nth 1 pins)) (issue (nth 2 pins)) (digits (ts-fb-ticks 63 3 pins))
        (terminal (nth 66 pins)) (held (ts-fb-ticks 60 67 pins)) (store (nth 127 pins)) (at (ts-mp-state-at 128 pins prior)))
 (implies (and (member-equal pc '(69 73)) (ts-matrix-div-domain pc row ell pos limit) (ts-nc-live-window-p 136 pins prior)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (and (ts-fr-read-p pc (ts-fr-weight-bank (1- pc)) row read hold prior)
        (ts-fd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior))
        (ts-pr-division-rows-hold-p pc (ts-fb-ticks 128 0 pins) prior)
        (ts-matrix-site-p (1+ pc) row 0 ell pos limit) (ts-matrix-aligned-p (1+ pc) 0 row 0 ell pos limit (ts-mp-env-at 128 pins prior))
        (ts-ff-frame-aux-p at))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 136) (i 128))
        (:instance ts-scale-live-interval (k 0) (n 128))
        (:instance ts-ff-frame-the-whole-fixed-division-keeps-the-activation-lookup-latch (pins (ts-fb-ticks 128 0 pins)))
        (:instance ts-matrix-div-one-reached-division-supplies-the-entire-numerical-window-and-the-clipping-entry
          (read (nth 0 pins)) (hold (nth 1 pins)) (issue (nth 2 pins)) (digits (ts-fb-ticks 63 3 pins))
          (terminal (nth 66 pins)) (held (ts-fb-ticks 60 67 pins)) (store (nth 127 pins)) (next (nth 128 pins))))
    :in-theory (union-theories '(ts-matrix-div-bank ts-scale-base ts-scale-length ts-ff-frame-aux-p ts-mp-env-at
       ts-fp-the-safe-flag-predicate-reads-only-prior-registers ts-scale-divider-input-history ts-scale-division-after
       (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-scale-the-136-clock-history-supplies-the-whole-gate-or-up-scaling-record-and-successor
 (let* ((clip (1+ pc)) (out (ts-mp-state-at 136 pins prior)) (record (ts-scale-record pins)))
 (implies (and (member-equal pc '(69 73)) (ts-matrix-div-domain pc row ell pos limit) (ts-nc-live-window-p 136 pins prior)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (and (ts-ff-scale-record-p pc row record prior) (ts-ff-frame-aux-p out)
        (ts-matrix-aligned-p clip 8 row 0 ell pos limit (ts-qn-env q out)))))
 :hints (("Goal" :use (ts-scale-division-entry-on-the-flat-history
       (:instance ts-scale-tick-state (n 8) (k 128) (i 8))
       (:instance ts-scale-prefix-live (n 8) (k 128) (i 8))
       (:instance ts-matrix-one-reached-instruction-supplies-all-the-gate-and-up-write-clocks (n 8) (pc (1+ pc)) (column 0)
           (pins (ts-fb-ticks 8 128 pins)) (prior (ts-mp-state-at 128 pins prior)))
       (:instance ts-matrix-the-eight-clock-end-state-is-aligned-for-any-next-pin (pc (1+ pc)) (column 0)
           (pins (ts-fb-ticks 8 128 pins)) (prior (ts-mp-state-at 128 pins prior)))
       (:instance ts-ff-frame-the-eight-clip-clocks-retain-the-activation-entry-conditions
           (pc (1+ pc)) (pins (ts-fb-ticks 8 128 pins)) (prior (ts-mp-state-at 128 pins prior))))
    :cases ((equal pc 69))
    :in-theory (union-theories '(ts-ff-scale-record-p ts-ff-scale-scale-row-p ts-scale-record ts-scale-length ts-scale-clip-entry-env
       ts-scale-divider-input-history ts-scale-division-after ts-scale-nth-cons member-equal car-cons cdr-cons (:e member-equal) (:e zp) (:e natp) (:e <)
       (:e binary-+) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-scale-records (n pins)
 (if (zp n) nil (cons (ts-scale-record pins) (ts-scale-records (1- n) (nthcdr 136 pins)))))
(local (defun ts-scale-row-induct (n row pins prior)
 (if (zp n) (list row pins prior)
   (ts-scale-row-induct (1- n) (1+ row) (nthcdr 136 pins) (ts-mp-state-at 136 pins prior)))))
(local (defthm ts-scale-row-range
 (implies (and (natp row) (posp n) (<= (+ row n) 172))
   (and (< row 172) (unsigned-byte-p 8 row) (natp (1- n)) (natp (1+ row))
        (equal (+ (1+ row) (1- n)) (+ row n)) (<= (+ (1+ row) (1- n)) 172)
        (implies (not (< (1+ row) 172)) (equal row 171))))
 :rule-classes nil :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-scale-row-clock-count
 (implies (posp n) (and (natp (* 136 n)) (<= 136 (* 136 n)) (natp (1- n)) (natp (* 136 (1- n)))
      (equal (+ 136 (* 136 (1- n))) (* 136 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(defun ts-scale-row-entry (pc row ell pos limit env)
 (if (< row 172) (ts-ds-aligned-p (1+ pc) 0 row ell pos limit env)
                 (ts-matrix-aligned-p (+ 2 pc) 8 171 0 ell pos limit env)))
(local (defthmd ts-scale-domain
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (unsigned-byte-p 8 row) (< row 172))
  (and (member-equal (1+ pc) '(69 73)) (ts-matrix-div-domain (1+ pc) row ell pos limit)))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (enable ts-matrix-div-domain ts-matrix-site-p ts-matrix-div-bank ts-fr-width ts-fr-weight-bank member-equal)))))
(local (defthmd ts-scale-row-end
 (implies (and (member-equal pc '(68 72)) (natp row) (< row 172) (ts-ff-frame-aux-p out)
      (ts-matrix-aligned-p (+ 2 pc) 8 row 0 ell pos limit (ts-qn-env q out)))
  (ts-scale-row-entry pc (1+ row) ell pos limit (ts-qn-env q out)))
 :hints (("Goal" :cases ((< (1+ row) 172) (equal pc 68)) :use ((:instance ts-scale-row-range (n 1)))
   :in-theory (union-theories '(ts-scale-row-entry ts-matrix-aligned-p ts-matrix-coordinate ts-matrix-columns ts-matrix-row-count
    ts-ds-aligned-p ts-ds-coordinate ts-ff-frame-aux-p ts-fp-the-safe-flag-predicate-reads-only-prior-registers
    member-equal car-cons cdr-cons natp acl2::commutativity-of-+ (:e car) (:e cdr) (:e consp) (:e posp) (:e binary-+) (:e member-equal) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scale-live-row
 (implies (and (posp n) (ts-nc-live-window-p (* 136 n) pins prior))
    (and (ts-nc-live-window-p 136 pins prior) (ts-nc-live-window-p (* 136 (1- n)) (nthcdr 136 pins) (ts-mp-state-at 136 pins prior))))
 :hints (("Goal" :use (ts-scale-row-clock-count
        (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 136 n)) (i 136))
        (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 136) (n (* 136 (1- n)))))
     :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-scale-two-steps (equal (+ 1 (+ 1 pc)) (+ 2 pc))
  :hints (("Goal" :in-theory (enable acl2::associativity-of-+)))))
(local (defthmd ts-scale-reached-row
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (posp n) (<= (+ row n) 172)
   (ts-nc-live-window-p (* 136 n) pins prior) (ts-scale-row-entry pc row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
   (let ((out (ts-mp-state-at 136 pins prior)))
    (and (ts-ff-scale-record-p (1+ pc) row (ts-scale-record pins) prior) (ts-ff-frame-aux-p out)
        (ts-scale-row-entry pc (1+ row) ell pos limit (ts-mp-env-at 0 (nthcdr 136 pins) out)))))
 :hints (("Goal" :use (ts-scale-live-row ts-scale-row-range ts-scale-domain
      (:instance ts-scale-the-136-clock-history-supplies-the-whole-gate-or-up-scaling-record-and-successor
          (pc (1+ pc)) (q (nth 0 (nthcdr 136 pins))))
      (:instance ts-scale-row-end (out (ts-mp-state-at 136 pins prior)) (q (nth 0 (nthcdr 136 pins)))))
   :in-theory (union-theories '(ts-scale-row-entry ts-scale-first-env ts-scale-two-steps
      (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-scale-one-division-entry-determines-all-remaining-rounded-writes-and-the-final-controller-state
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (natp n) (<= (+ row n) 172)
   (ts-nc-live-window-p (* 136 n) pins prior) (ts-scale-row-entry pc row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-ff-frame-aux-p prior))
  (let ((out (ts-mp-state-at (* 136 n) pins prior)))
   (and (ts-ff-scaling-p n row pc (ts-scale-records n pins) prior)
        (equal (ts-pr-after n (ts-scale-records n pins) prior) out) (ts-ff-frame-aux-p out)
        (ts-scale-row-entry pc (+ row n) ell pos limit (ts-mp-env-at (* 136 n) pins prior)))))
 :hints (("Goal" :induct (ts-scale-row-induct n row pins prior)
      :in-theory (union-theories '((:induction ts-scale-row-induct) zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-scale-row-clock-count ts-scale-row-range ts-scale-live-row ts-scale-reached-row
        (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 136) (j (* 136 (1- n))))
        (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 136) (j (* 136 (1- n)))))
     :expand ((ts-scale-records n pins) (:free (nn r records) (ts-ff-scaling-p nn r pc records prior))
                              (:free (nn records) (ts-pr-after nn records prior)))
     :in-theory (union-theories '(ts-scale-the-136-clock-divider-record-ends-at-its-original-history-state
          natp posp zp car-cons cdr-cons (:e consp) (:e natp) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-ff-scaling-p ts-scale-records ts-pr-after ts-mp-state-at natp zp
       acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e binary-*) (:e endp) (:e zp) (:e equal)) (theory 'minimal-theory)))))


(defun ts-scale-pass (pins)
 (list (ts-mat-windows 172 pins) (ts-mat-rows 172 (nthcdr 1376 pins)) (ts-scale-records 172 (nthcdr 89440 pins))))
(local (defthmd ts-scale-last-write-enters-next-program-site
 (implies (and (member-equal pc '(68 72)) (ts-scale-row-entry pc 172 ell pos limit env))
   (ts-matrix-aligned-p (+ 3 pc) 0 0 0 ell pos limit env))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (union-theories '(ts-scale-row-entry ts-matrix-aligned-p ts-matrix-coordinate
    ts-matrix-columns ts-matrix-row-count member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e binary-+) (:e <) (:e equal))
    (theory 'minimal-theory))))))
(defthmd ts-scale-the-112832-clock-history-executes-a-whole-trained-projection-and-enters-its-successor
 (let ((pass (ts-scale-pass pins)) (out (ts-mp-state-at 112832 pins prior)))
  (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
    (ts-matrix-aligned-p (ts-fm-clear-pc pc) 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
    (ts-ff-frame-aux-p prior) (ts-nc-live-window-p 112832 pins prior))
   (and (ts-ff-pass-p pc ell pass prior) (equal (ts-ff-pass-after pass prior) out)
        (ts-ff-frame-aux-p out) (ts-matrix-aligned-p (+ 3 pc) 0 0 0 ell pos limit (ts-mp-env-at 112832 pins prior)))))
 :hints (("Goal" :use (
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 89440) (n 112832))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 89440) (n 23392))
       ts-mat-a-single-uncancelled-history-determines-the-clear-and-multiply-schedules-and-division-entry
       ts-ff-frame-the-entire-89440-clock-run-reaches-the-first-division-with-its-required-control-state
       (:instance ts-scale-one-division-entry-determines-all-remaining-rounded-writes-and-the-final-controller-state
         (n 172) (row 0) (pins (nthcdr 89440 pins)) (prior (ts-mp-state-at 89440 pins prior)))
       (:instance ts-scale-last-write-enters-next-program-site (env (ts-mp-env-at 112832 pins prior))))
    :in-theory (union-theories '(ts-ff-pass-p ts-ff-pass-after ts-ff-project-p ts-ff-project-after ts-scale-pass ts-scale-nth-cons
       ts-scale-row-entry ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e zp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-scale-up-domain
 (implies (ts-matrix-site-p 68 0 0 ell pos limit) (ts-matrix-site-p 72 0 0 ell pos limit))
 :hints (("Goal" :in-theory (enable ts-matrix-site-p)))))
(defthmd ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
 (let* ((w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))) (out (ts-mp-state-at 225664 pins prior)))
  (implies (and (ts-matrix-site-p 68 0 0 ell pos limit) (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
      (ts-ff-frame-aux-p prior) (ts-nc-live-window-p 225664 pins prior))
   (and (ts-ff-both-passes-p ell w1 w3 prior) (equal (ts-ff-after-both w1 w3 prior) out)
        (ts-ff-frame-aux-p out) (ts-matrix-aligned-p 75 0 0 0 ell pos limit (ts-mp-env-at 225664 pins prior)))))
 :hints (("Goal" :use (ts-scale-up-domain
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 225664) (i 112832))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 112832) (n 112832))
       (:instance ts-scale-the-112832-clock-history-executes-a-whole-trained-projection-and-enters-its-successor (pc 68))
       (:instance ts-scale-the-112832-clock-history-executes-a-whole-trained-projection-and-enters-its-successor
           (pc 72) (pins (nthcdr 112832 pins)) (prior (ts-mp-state-at 112832 pins prior))))
    :in-theory (union-theories '(ts-ff-both-passes-p ts-ff-after-both (:e ts-fm-clear-pc)
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       (:e natp) (:e <) (:e binary-+) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
