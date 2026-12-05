; Derive the clear and multiply schedule and all exact trained dots from one 89,440-clock pin history.
(in-package "SV")
(include-book "fitted-trained-matrix-instruction-clocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (defun ts-mat-count (n) (if (zp n) 0 (1+ (ts-mat-count (1- n))))))

; A bounded window has exactly the same samples, states and observations as the original prefix.
(local (defthmd ts-mat-prefix-index
 (implies (and (posp n) (natp k) (<= n k)) (and (natp (1- n)) (< (1- n) k) (<= (1- n) k)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-mat-prefix-state
 (implies (and (natp n) (natp k) (<= n k))
     (equal (ts-mp-state-at n (take k pins) prior) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-mat-count n)
      :in-theory (union-theories '((:induction ts-mat-count) ts-mp-state-at zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ts-mat-prefix-index
    :expand ((ts-mp-state-at n (take k pins) prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(acl2::nth-of-take nfix posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mat-prefix-env
 (implies (and (natp i) (natp k) (< i k))
     (equal (ts-mp-env-at i (take k pins) prior) (ts-mp-env-at i pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at ts-mat-prefix-state acl2::nth-of-take nfix natp) (theory 'minimal-theory))))))
(local (defthmd ts-mat-prefix-live
 (implies (and (natp n) (natp k) (<= n k))
    (equal (ts-nc-live-window-p n (take k pins) prior) (ts-nc-live-window-p n pins prior)))
 :hints (("Goal" :induct (ts-mat-count n)
   :in-theory (union-theories '((:induction ts-mat-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ts-mat-prefix-index
    :expand ((ts-nc-live-window-p n (take k pins) prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-mat-prefix-env acl2::nth-of-take nfix posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-mat-windows (n pins)
 (if (zp n) nil (cons (take 8 pins) (ts-mat-windows (1- n) (nthcdr 8 pins)))))
(local (defun ts-mat-column-induct (n col pins prior)
 (if (zp n) (list col pins prior)
    (ts-mat-column-induct (1- n) (1+ col) (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))))
(local (defthmd ts-mat-eight-step-arithmetic
 (implies (posp n) (and (natp (* 8 n)) (<= 8 (* 8 n)) (natp (* 8 (1- n))) (natp (1- n))
       (equal (+ 8 (* 8 (1- n))) (* 8 n))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history
 (implies (natp n)
   (equal (ts-sscan-finish n (ts-mat-windows n pins) prior) (ts-mp-state-at (* 8 n) pins prior)))
 :hints (("Goal" :induct (ts-mat-column-induct n 0 pins prior)
     :in-theory (union-theories '((:induction ts-mat-column-induct) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-mat-eight-step-arithmetic
         (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 8) (j (* 8 (1- n)))))
     :expand ((ts-mat-windows n pins) (:free (cs) (ts-sscan-finish n cs prior)))
     :in-theory (union-theories '(ts-mat-prefix-state car-cons cdr-cons natp posp zp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-mat-windows ts-sscan-finish ts-mp-state-at zp natp (:e binary-*) (:e zp)) (theory 'minimal-theory)))))

(defun ts-mat-column-entry (pc row col ell pos limit env)
 (if (< col 64) (ts-matrix-aligned-p pc 0 row col ell pos limit env)
                (ts-matrix-aligned-p pc 8 row 63 ell pos limit env)))
(local (defthm ts-mat-column-range
 (implies (and (natp col) (posp n) (<= (+ col n) 64))
  (and (< col 64) (unsigned-byte-p 6 col) (natp (1+ col)) (natp (1- n))
       (equal (+ (1+ col) (1- n)) (+ col n)) (<= (+ (1+ col) (1- n)) 64)
       (implies (not (< (1+ col) 64)) (equal col 63))))
 :rule-classes nil
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-mat-column-domain
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc row 0 ell pos limit) (unsigned-byte-p 6 col))
      (ts-matrix-site-p pc row col ell pos limit))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (enable ts-matrix-site-p ts-matrix-columns member-equal unsigned-byte-p integer-range-p)))))
(local (defthmd ts-mat-advance-column
 (implies (and (member-equal pc '(68 72)) (natp col) (< col 64)
       (ts-matrix-aligned-p pc 8 row col ell pos limit env))
   (ts-mat-column-entry pc row (1+ col) ell pos limit env))
 :hints (("Goal" :cases ((equal pc 68) (< (1+ col) 64))
   :use ((:instance ts-mat-column-range (n 1)))
   :in-theory (union-theories '(ts-mat-column-entry ts-matrix-aligned-p ts-matrix-coordinate ts-matrix-columns natp
      member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e <) (:e posp) (:e equal) acl2::commutativity-of-+)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mat-live-chunk
 (implies (and (posp n) (ts-nc-live-window-p (* 8 n) pins prior))
   (and (ts-nc-live-window-p 8 (take 8 pins) prior)
        (ts-nc-live-window-p (* 8 (1- n)) (nthcdr 8 pins) (ts-mp-state-at 8 pins prior))))
 :hints (("Goal" :use (ts-mat-eight-step-arithmetic
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 8 n)) (i 8))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n (* 8 (1- n)))))
    :in-theory (union-theories '(ts-mat-prefix-live (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mat-entry-environment
 (equal (ts-qn-env (nth 0 pins) prior) (ts-mp-env-at 0 pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior))
         :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-mat-initial-chunk-controls
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc row 0 ell pos limit) (natp col) (posp n) (<= (+ col n) 64)
     (ts-nc-live-window-p (* 8 n) pins prior) (ts-mat-column-entry pc row col ell pos limit (ts-mp-env-at 0 pins prior)))
  (and (ts-fu-coordinate-p pc ell row col (take 8 pins) prior) (ts-fw-slot-p 8 pc row (take 8 pins) prior)
       (ts-mat-column-entry pc row (1+ col) ell pos limit (ts-mp-env-at 0 (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))))
 :hints (("Goal" :use (ts-mat-column-range ts-mat-column-domain ts-mat-live-chunk
     (:instance ts-matrix-each-of-the-five-multiply-instructions-fetches-its-trained-coefficient-and-normalized-column (column col) (pins (take 8 pins)))
     (:instance ts-matrix-one-reached-instruction-supplies-all-the-gate-and-up-write-clocks (n 8) (column col) (pins (take 8 pins)))
     (:instance ts-matrix-the-eight-clock-end-state-is-aligned-for-any-next-pin (column col) (pins (take 8 pins)) (q (nth 0 (nthcdr 8 pins))))
     (:instance ts-mat-advance-column (env (ts-mp-env-at 0 (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))))
   :in-theory (union-theories '(ts-mat-column-entry ts-mat-entry-environment ts-mat-prefix-state ts-mat-prefix-env
      member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mat-one-reached-gate-or-up-column-determines-all-remaining-read-and-multiply-windows
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc row 0 ell pos limit) (natp col) (natp n) (<= (+ col n) 64)
    (ts-nc-live-window-p (* 8 n) pins prior) (ts-mat-column-entry pc row col ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fq-run-p n pc ell row col (ts-mat-windows n pins) prior)
        (ts-mat-column-entry pc row (+ col n) ell pos limit (ts-mp-env-at (* 8 n) pins prior))))
 :hints (("Goal" :induct (ts-mat-column-induct n col pins prior)
     :in-theory (union-theories '((:induction ts-mat-column-induct) zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-mat-column-range ts-mat-initial-chunk-controls ts-mat-live-chunk ts-mat-eight-step-arithmetic
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 8) (j (* 8 (1- n)))))
     :expand ((ts-mat-windows n pins) (:free (nn jj windows) (ts-fq-run-p nn pc ell row jj windows prior)))
     :in-theory (union-theories '(ts-mat-prefix-state natp posp zp car-cons cdr-cons (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-fq-run-p zp natp acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e zp) (:e binary-*))
                    (theory 'minimal-theory)))))

(defun ts-mat-rows (n pins)
 (if (zp n) nil (cons (ts-mat-windows 64 pins) (ts-mat-rows (1- n) (nthcdr 512 pins)))))
(local (defun ts-mat-row-induct (n row pins prior)
 (if (zp n) (list row pins prior)
   (ts-mat-row-induct (1- n) (1+ row) (nthcdr 512 pins) (ts-mp-state-at 512 pins prior)))))
(local (defthm ts-mat-row-range
 (implies (and (natp row) (posp n) (<= (+ row n) 172))
   (and (< row 172) (unsigned-byte-p 8 row) (natp (1- n)) (natp (1+ row))
        (equal (+ (1+ row) (1- n)) (+ row n)) (<= (+ (1+ row) (1- n)) 172)
        (implies (not (< (1+ row) 172)) (equal row 171))))
 :rule-classes nil :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-mat-row-domain
 (implies (and (member-equal pc '(67 68 71 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (unsigned-byte-p 8 row) (< row 172))
    (ts-matrix-site-p pc row 0 ell pos limit))
 :hints (("Goal" :in-theory (enable ts-matrix-site-p ts-matrix-row-count member-equal)))))
(local (defthmd ts-mat-row-clock-count
 (implies (posp n) (and (natp (* 512 n)) (<= 512 (* 512 n)) (natp (1- n)) (natp (* 512 (1- n)))
      (equal (+ 512 (* 512 (1- n))) (* 512 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(defun ts-mat-row-entry (pc row last-col ell pos limit env)
 (if (< row 172) (ts-matrix-aligned-p pc 0 row 0 ell pos limit env)
                 (ts-matrix-aligned-p pc 8 171 last-col ell pos limit env)))
(local (defthmd ts-mat-mac-row-end
 (implies (and (member-equal pc '(68 72)) (natp row) (< row 172) (ts-matrix-aligned-p pc 8 row 63 ell pos limit env))
   (ts-mat-row-entry pc (1+ row) 63 ell pos limit env))
 :hints (("Goal" :cases ((< (1+ row) 172)) :use ((:instance ts-mat-row-range (n 1)))
  :in-theory (union-theories '(ts-matrix-aligned-p ts-matrix-coordinate ts-mat-row-entry ts-matrix-row-count ts-matrix-columns
    member-equal car-cons cdr-cons natp acl2::commutativity-of-+ (:e car) (:e cdr) (:e consp) (:e posp) (:e binary-+) (:e member-equal) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mat-live-mac-row
 (implies (and (posp n) (ts-nc-live-window-p (* 512 n) pins prior))
    (and (ts-nc-live-window-p 512 pins prior) (ts-nc-live-window-p (* 512 (1- n)) (nthcdr 512 pins) (ts-mp-state-at 512 pins prior))))
 :hints (("Goal" :use (ts-mat-row-clock-count
        (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 512 n)) (i 512))
        (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 512) (n (* 512 (1- n)))))
     :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mat-reached-row
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (posp n) (<= (+ row n) 172)
   (ts-nc-live-window-p (* 512 n) pins prior) (ts-mat-row-entry pc row 63 ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fq-run-p 64 pc ell row 0 (ts-mat-windows 64 pins) prior)
        (ts-mat-row-entry pc (1+ row) 63 ell pos limit (ts-mp-env-at 0 (nthcdr 512 pins) (ts-mp-state-at 512 pins prior)))))
 :hints (("Goal" :use (ts-mat-live-mac-row ts-mat-row-range ts-mat-row-domain
      (:instance ts-mat-one-reached-gate-or-up-column-determines-all-remaining-read-and-multiply-windows (n 64) (col 0))
      (:instance ts-mat-mac-row-end (env (ts-mp-env-at 512 pins prior)))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 512) (j 0)))
   :in-theory (union-theories '(ts-mat-column-entry ts-mat-row-entry member-equal car-cons cdr-cons
      (:e member-equal) (:e car) (:e cdr) (:e consp) (:e natp) (:e binary-*) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mat-one-entry-determines-the-multiply-schedule-and-terminal-state-of-all-remaining-rows
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (natp n) (<= (+ row n) 172)
    (ts-nc-live-window-p (* 512 n) pins prior) (ts-mat-row-entry pc row 63 ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fm-rows-p n row pc ell (ts-mat-rows n pins) prior)
        (equal (ts-fm-after n (ts-mat-rows n pins) prior) (ts-mp-state-at (* 512 n) pins prior))
        (ts-mat-row-entry pc (+ row n) 63 ell pos limit (ts-mp-env-at (* 512 n) pins prior))))
 :hints (("Goal" :induct (ts-mat-row-induct n row pins prior)
      :in-theory (union-theories '((:induction ts-mat-row-induct) zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-mat-row-clock-count ts-mat-row-range ts-mat-live-mac-row ts-mat-reached-row
        (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 512) (j (* 512 (1- n))))
        (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 512) (j (* 512 (1- n)))))
     :expand ((ts-mat-rows n pins) (:free (nn r rows) (ts-fm-rows-p nn r pc ell rows prior)) (:free (nn rows) (ts-fm-after nn rows prior)))
     :in-theory (union-theories '(ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history
          natp posp zp car-cons cdr-cons (:e consp) (:e natp) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-fm-rows-p ts-mat-rows ts-fm-after ts-mp-state-at natp zp
       acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e binary-*) (:e endp) (:e zp) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd ts-mat-clear-row-end
 (implies (and (member-equal pc '(67 71)) (natp row) (< row 172) (ts-matrix-aligned-p pc 8 row 0 ell pos limit env))
    (ts-mat-row-entry pc (1+ row) 0 ell pos limit env))
 :hints (("Goal" :cases ((< (1+ row) 172)) :use ((:instance ts-mat-row-range (n 1)))
    :in-theory (union-theories '(ts-mat-row-entry ts-matrix-aligned-p ts-matrix-coordinate ts-matrix-columns ts-matrix-row-count
      member-equal car-cons cdr-cons natp acl2::commutativity-of-+ (:e member-equal) (:e car) (:e cdr) (:e consp) (:e posp) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mat-reached-clear
 (implies (and (member-equal pc '(67 71)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp row) (posp n) (<= (+ row n) 172)
   (ts-nc-live-window-p (* 8 n) pins prior) (ts-mat-row-entry pc row 0 ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fc-window-p 8 pc row (take 8 pins) prior)
        (ts-mat-row-entry pc (1+ row) 0 ell pos limit (ts-mp-env-at 0 (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))))
 :hints (("Goal" :use (ts-mat-live-chunk ts-mat-row-range ts-mat-row-domain
       (:instance ts-matrix-one-reached-instruction-supplies-all-the-gate-and-up-write-clocks (n 8) (column 0) (pins (take 8 pins)))
       (:instance ts-matrix-the-eight-clock-end-state-is-aligned-for-any-next-pin (column 0) (pins (take 8 pins)) (q (nth 0 (nthcdr 8 pins))))
       (:instance ts-mat-clear-row-end (env (ts-mp-env-at 0 (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))))
   :in-theory (union-theories '(ts-mat-row-entry ts-mat-entry-environment ts-mat-prefix-state ts-mat-prefix-env
      member-equal car-cons cdr-cons (:e member-equal) (:e car) (:e cdr) (:e consp) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mat-one-clear-entry-determines-all-remaining-gate-or-up-clears
 (implies (and (member-equal pc '(67 71)) (ts-matrix-site-p pc 0 0 ell pos limit) (natp n) (natp row) (<= (+ row n) 172)
    (ts-nc-live-window-p (* 8 n) pins prior) (ts-mat-row-entry pc row 0 ell pos limit (ts-mp-env-at 0 pins prior)))
   (and (ts-fc-clear-rows-p n pc row (ts-mat-windows n pins) prior)
        (ts-mat-row-entry pc (+ row n) 0 ell pos limit (ts-mp-env-at (* 8 n) pins prior))))
 :hints (("Goal" :induct (ts-mat-column-induct n row pins prior)
     :in-theory (union-theories '((:induction ts-mat-column-induct) zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-mat-row-range ts-mat-reached-clear ts-mat-live-chunk ts-mat-eight-step-arithmetic
       (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 8) (j (* 8 (1- n)))))
     :expand ((ts-mat-windows n pins) (:free (nn r windows) (ts-fc-clear-rows-p nn pc r windows prior)))
     :in-theory (union-theories '(ts-mat-prefix-state acl2::len-of-take nfix posp natp zp car-cons cdr-cons
          (:e nfix) (:e natp) (:e <) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-fc-clear-rows-p ts-mat-windows zp natp acl2::commutativity-of-+ acl2::unicity-of-0 fix
          (:e zp) (:e binary-*) (:e endp)) (theory 'minimal-theory)))))
(local (defthmd ts-mat-dimensions-from-the-multiply
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit))
   (and (member-equal (ts-fm-clear-pc pc) '(67 71)) (equal (1+ (ts-fm-clear-pc pc)) pc)
        (ts-matrix-site-p (ts-fm-clear-pc pc) 0 0 ell pos limit)))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (enable ts-matrix-site-p ts-fm-clear-pc ts-matrix-row-count ts-matrix-columns member-equal)))))
(local (defthmd ts-mat-last-cleared-row-enters-matrix
 (implies (and (member-equal pc '(68 72)) (ts-mat-row-entry (ts-fm-clear-pc pc) 172 0 ell pos limit env))
      (ts-mat-row-entry pc 0 63 ell pos limit env))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (union-theories '(ts-mat-row-entry ts-matrix-aligned-p ts-matrix-coordinate ts-fm-clear-pc
       ts-matrix-columns ts-matrix-row-count member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-mat-last-matrix-row-enters-divide
 (implies (and (member-equal pc '(68 72)) (ts-mat-row-entry pc 172 63 ell pos limit env))
      (ts-matrix-aligned-p (1+ pc) 0 0 0 ell pos limit env))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (union-theories '(ts-mat-row-entry ts-matrix-aligned-p ts-matrix-coordinate
       ts-matrix-columns ts-matrix-row-count member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-mat-a-single-uncancelled-history-determines-the-clear-and-multiply-schedules-and-division-entry
 (let* ((clear-pc (ts-fm-clear-pc pc)) (clears (ts-mat-windows 172 pins)) (rows (ts-mat-rows 172 (nthcdr 1376 pins)))
        (cleared (ts-mp-state-at 1376 pins prior)) (out (ts-mp-state-at 89440 pins prior)))
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
              (ts-matrix-aligned-p clear-pc 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
              (ts-nc-live-window-p 89440 pins prior))
   (and (ts-fc-clear-rows-p 172 clear-pc 0 clears prior) (ts-fm-rows-p 172 0 pc ell rows cleared)
        (equal (ts-ff-products clears rows prior) out)
        (ts-matrix-aligned-p (1+ pc) 0 0 0 ell pos limit (ts-mp-env-at 89440 pins prior)))))
 :hints (("Goal" :use (ts-mat-dimensions-from-the-multiply
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 1376) (n 89440))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 1376) (n 88064))
      (:instance ts-mat-one-clear-entry-determines-all-remaining-gate-or-up-clears (n 172) (row 0) (pc (ts-fm-clear-pc pc)))
      (:instance ts-mat-last-cleared-row-enters-matrix (env (ts-mp-env-at 1376 pins prior)))
      (:instance ts-mat-one-entry-determines-the-multiply-schedule-and-terminal-state-of-all-remaining-rows
          (row 0) (n 172) (pins (nthcdr 1376 pins)) (prior (ts-mp-state-at 1376 pins prior)))
      (:instance ts-mat-last-matrix-row-enters-divide (env (ts-mp-env-at 89440 pins prior)))
)
    :in-theory (union-theories '(ts-ff-products ts-mat-row-entry
        ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history
        ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
        (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-mat-normalization-survives-clear
  (let ((cleared (ts-sscan-finish 172 clears prior)))
   (implies (and (member-equal pc '(68 72)) (ts-fc-clear-rows-p 172 (ts-fm-clear-pc pc) 0 clears prior)
                 (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
     (ts-head-logit-frame-realizes-reference-normalization-p cleared ram tape)))
 :hints (("Goal" :use ((:instance ts-ff-scale-clearing-the-bank-preserves-the-opposite-bank-and-both-original-input-vectors
        (pc (ts-fm-clear-pc pc)) (n 172) (row 0) (chunks clears) (probe 0)
        (column (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-sscan-finish 172 clears prior) ram tape)))
      (:instance ts-head-logit-frame-realizes-reference-normalization-p-necc (frame prior) (normalized ram)
        (column (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-sscan-finish 172 clears prior) ram tape))))
    :expand ((ts-head-logit-frame-realizes-reference-normalization-p (ts-sscan-finish 172 clears prior) ram tape))
    :in-theory (union-theories '(ts-fm-clear-pc (:e member-equal) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mat-the-89440-clock-clear-and-multiply-reaches-the-first-division-with-all-trained-dots
 (let ((out (ts-mp-state-at 89440 pins prior)))
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
              (ts-matrix-aligned-p (ts-fm-clear-pc pc) 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
              (ts-nc-live-window-p 89440 pins prior) (unsigned-byte-p 9 probe) (< probe 172)
              (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (and (equal (logext 40 (ts-gw-word (equal pc 68) probe out)) (ts-fq-dot pc ell probe ram tape))
        (ts-matrix-aligned-p (1+ pc) 0 0 0 ell pos limit (ts-mp-env-at 89440 pins prior)))))
 :hints (("Goal" :use (ts-mat-a-single-uncancelled-history-determines-the-clear-and-multiply-schedules-and-division-entry
       (:instance ts-mat-normalization-survives-clear (clears (ts-mat-windows 172 pins)))
       (:instance ts-fm-a-complete-gate-or-up-matrix-holds-all-172-exact-trained-dots
         (clears (ts-mat-windows 172 pins)) (rows (ts-mat-rows 172 (nthcdr 1376 pins)))))
    :in-theory (union-theories '(ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history ts-ff-products
        ts-matrix-site-p acl2::unsigned-byte-p-forward natp (:e natp) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
