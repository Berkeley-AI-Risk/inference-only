; Derive every physical row and column in the two trained projection matrices from one entry.
(in-package "SV")
(include-book "fitted-projection-instruction-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

; A row is a list of consecutive eight-clock MAC windows.
(defun ts-ms-pin (chunks next) (if (consp chunks) (nth 0 (car chunks)) next))
(defun ts-ms-live (n mac chunks prior)
 (if (zp n) (endp chunks)
    (and (consp chunks) (equal (len (car chunks)) 8) (ts-nc-live-window-p 8 (car chunks) prior)
         (ts-mc-short-defined-p mac (car chunks) prior)
         (ts-ms-live (1- n) mac (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))
(defun ts-ms-column-entry (pc row column ell pos limit env)
 (if (< column (ts-pr-columns pc))
   (ts-mc-aligned-p (ts-wd-mac pc) 0 row column ell pos limit env)
   (ts-mc-aligned-p (ts-wd-mac pc) 8 row (1- (ts-pr-columns pc)) ell pos limit env)))
(local (defthmd ts-ms-width-agreement
 (implies (member-equal pc '(55 86))
   (and (equal (ts-mc-columns (ts-wd-mac pc)) (ts-pr-columns pc))
        (member-equal (ts-wd-mac pc) *ts-mc-sites*)))
 :hints (("Goal" :in-theory (enable ts-wd-mac ts-pr-columns ts-mc-columns member-equal)))))
(local (defthm ts-ms-range
 (implies (and (member-equal pc '(55 86)) (posp n) (natp column) (<= (+ n column) (ts-pr-columns pc)))
  (and (< column (ts-pr-columns pc)) (unsigned-byte-p 8 column) (natp (1+ column)) (natp (1- n))
       (<= (+ (1- n) (1+ column)) (ts-pr-columns pc))
       (implies (not (< (1+ column) (ts-pr-columns pc))) (equal column (1- (ts-pr-columns pc))))))
 :rule-classes nil
 :hints (("Goal" :in-theory (enable ts-pr-columns unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-ms-column-in-domain
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) row 0 ell pos limit)
         (unsigned-byte-p 8 column) (< column (ts-pr-columns pc)))
   (ts-mc-site-p (ts-wd-mac pc) row column ell pos limit))
 :hints (("Goal" :use (ts-ms-width-agreement) :in-theory (union-theories '(ts-mc-site-p) (theory 'minimal-theory))))))
(local (defthm ts-ms-last-column
 (implies (and (natp column) (< column (ts-pr-columns pc)) (not (< (1+ column) (ts-pr-columns pc))))
   (equal column (1- (ts-pr-columns pc))))
 :rule-classes nil :hints (("Goal" :in-theory (enable ts-pr-columns natp)))))
(local (defthmd ts-ms-advance-column
 (implies (and (member-equal pc '(55 86)) (natp column) (< column (ts-pr-columns pc))
       (ts-mc-aligned-p (ts-wd-mac pc) 8 row column ell pos limit env))
   (ts-ms-column-entry pc row (1+ column) ell pos limit env))
 :hints (("Goal" :cases ((< (1+ column) (ts-pr-columns pc)))
  :use (ts-ms-width-agreement ts-ms-last-column)
  :in-theory (union-theories '(ts-mc-aligned-p ts-mc-coordinate ts-ms-column-entry ts-wd-mac ts-pr-columns ts-mc-columns
       natp (:e member-equal) (:e <) (:e binary-+) (:e equal) acl2::commutativity-of-+)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ms-column-start-env
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-ms-live-head
 (implies (and (posp n) (ts-ms-live n mac chunks prior))
  (and (consp chunks) (equal (len (car chunks)) 8) (ts-nc-live-window-p 8 (car chunks) prior) (ts-mc-short-defined-p mac (car chunks) prior)
       (ts-ms-live (1- n) mac (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
 :hints (("Goal" :expand ((ts-ms-live n mac chunks prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory))))))
(local (defthmd ts-ms-multiply-add-auxiliary-contact
 (implies (and (member-equal pc '(55 86)) (ts-mc-short-defined-p (ts-wd-mac pc) pins prior) (equal pc 55))
   (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-mc-short-defined-p ts-wd-mac (:e member-equal) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ms-current-mac-supplies-its-operands-and-the-next-entry
 (let ((mac (ts-wd-mac pc)) (pins (car chunks)) (after (ts-mp-state-at 8 (car chunks) prior)))
  (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row 0 ell pos limit)
       (posp n) (natp column) (<= (+ n column) (ts-pr-columns pc)) (ts-ms-live n mac chunks prior)
       (ts-ms-column-entry pc row column ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
    (and (ts-wd-window-p 8 mac row pins prior) (ts-pair-coordinates-p pc ell row column pins prior)
         (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))
         (ts-ms-column-entry pc row (1+ column) ell pos limit (ts-qn-env (ts-ms-pin (cdr chunks) next) after)))))
 :hints (("Goal" :use (ts-ms-range ts-ms-column-in-domain (:instance ts-ms-live-head (mac (ts-wd-mac pc)))
      (:instance ts-mc-entry-to-either-multiply-add-establishes-every-required-read-coordinate (pins (car chunks)))
      (:instance ts-mc-one-reached-projection-instruction-determines-all-addressed-clocks (n 8) (pc (ts-wd-mac pc)) (pins (car chunks)))
      (:instance ts-mc-the-eight-clock-end-state-is-aligned-for-any-next-pin (pc (ts-wd-mac pc)) (pins (car chunks)) (q (ts-ms-pin (cdr chunks) next)))
      (:instance ts-ms-advance-column (env (ts-qn-env (ts-ms-pin (cdr chunks) next) (ts-mp-state-at 8 (car chunks) prior))))
      (:instance ts-ms-multiply-add-auxiliary-contact (pins (car chunks))))
    :in-theory (union-theories '(ts-ms-column-entry ts-ms-pin ts-ms-column-start-env (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-ms-induct (n column chunks prior)
 (if (zp n) (list column chunks prior)
   (ts-ms-induct (1- n) (1+ column) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))
(local (defthmd ts-ms-counted-endpoint
 (implies (and (natp n) (natp column))
  (and (equal (+ (1- n) (1+ column)) (+ n column)) (equal (+ 0 column) column)))
 :hints (("Goal" :in-theory (enable natp)))))
(defthmd ts-ms-one-reached-column-determines-the-rest-of-the-row-schedule
 (let ((mac (ts-wd-mac pc)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row 0 ell pos limit)
       (natp n) (natp column) (<= (+ n column) (ts-pr-columns pc)) (ts-ms-live n mac chunks prior)
       (ts-ms-column-entry pc row column ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
    (and (ts-src-windows-p n pc ell row column chunks prior)
         (ts-ms-column-entry pc row (+ n column) ell pos limit (ts-qn-env next (ts-src-after n chunks prior))))))
 :hints (("Goal" :induct (ts-ms-induct n column chunks prior)
     :in-theory (union-theories '((:induction ts-ms-induct) zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ms-current-mac-supplies-its-operands-and-the-next-entry ts-ms-counted-endpoint ts-ms-range
       (:instance ts-ms-live-head (mac (ts-wd-mac pc))))
    :expand ((:free (pc) (ts-src-windows-p n pc ell row column chunks prior)) (ts-src-after n chunks prior))
    :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-src-windows-p ts-src-after ts-ms-pin ts-ms-live endp
      acl2::unicity-of-0 fix ts-ms-counted-endpoint (:e binary-+) (:e equal) (:e zp) zp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ms-full-width
 (and (natp (ts-pr-columns pc)) (< 0 (ts-pr-columns pc)) (equal (+ (ts-pr-columns pc) 0) (ts-pr-columns pc))
      (not (< (ts-pr-columns pc) (ts-pr-columns pc))))
 :hints (("Goal" :in-theory (enable ts-pr-columns)))))
(defthmd ts-ms-one-row-entry-determines-all-sixty-four-or-one-hundred-seventy-two-multiply-adds
 (let ((width (ts-pr-columns pc)) (mac (ts-wd-mac pc)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p mac row 0 ell pos limit)
       (ts-ms-live width mac chunks prior)
       (ts-mc-aligned-p mac 0 row 0 ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
    (and (ts-src-windows-p width pc ell row 0 chunks prior)
         (ts-mc-aligned-p mac 8 row (1- width) ell pos limit (ts-qn-env next (ts-src-after width chunks prior))))))
 :hints (("Goal" :use ((:instance ts-ms-one-reached-column-determines-the-rest-of-the-row-schedule (n (ts-pr-columns pc)) (column 0))
    ts-ms-full-width)
   :in-theory (union-theories '(ts-ms-column-entry ts-ms-full-width (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ms-counted-macs-end-in-the-same-physical-state
 (equal (ts-wd-after (acl2::s14-project-terms n column weights src ell row ram rom tape) chunks prior)
        (ts-src-after n chunks prior))
 :hints (("Goal" :induct (ts-ms-induct n column chunks prior)
    :in-theory (union-theories '((:induction ts-ms-induct) acl2::s14-project-terms ts-wd-after ts-src-after
        endp car-cons cdr-cons zp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ms-row-state-agrees-with-the-count
 (equal (ts-wv-row-after pc ell row ram tape chunks prior) (ts-src-after (ts-pr-columns pc) chunks prior))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-row-after ts-wd-trained-pairs ts-ms-counted-macs-end-in-the-same-physical-state)
       (theory 'minimal-theory))))))
(defun ts-ms-rows-live (n pc rows prior)
 (if (zp n) (endp rows)
   (and (consp rows) (ts-ms-live (ts-pr-columns pc) (ts-wd-mac pc) (car rows) prior)
        (ts-ms-rows-live (1- n) pc (cdr rows) (ts-src-after (ts-pr-columns pc) (car rows) prior)))))
(defun ts-ms-row-pin (rows next)
 (if (consp rows) (ts-ms-pin (car rows) next) next))
(defun ts-ms-row-entry (pc row ell pos limit env)
 (if (< row 64) (ts-mc-aligned-p (ts-wd-mac pc) 0 row 0 ell pos limit env)
   (ts-mc-aligned-p (ts-wd-mac pc) 8 63 (1- (ts-pr-columns pc)) ell pos limit env)))
(local (defthm ts-ms-row-range
 (implies (and (natp row) (posp n) (<= (+ n row) 64))
  (and (unsigned-byte-p 6 row) (< row 64) (natp (1+ row)) (natp (1- n))
       (equal (+ (1- n) (1+ row)) (+ n row)) (<= (+ (1- n) (1+ row)) 64)
       (implies (not (< (1+ row) 64)) (equal row 63))))
 :rule-classes nil :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ms-row-domain
 (implies (and (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit) (unsigned-byte-p 6 row))
     (ts-mc-site-p (ts-wd-mac pc) row 0 ell pos limit))
 :hints (("Goal" :in-theory (union-theories '(ts-mc-site-p) (theory 'minimal-theory))))))
(local (defthmd ts-ms-each-completed-row-aligns-the-next
 (implies (and (member-equal pc '(55 86)) (unsigned-byte-p 6 row)
       (ts-mc-aligned-p (ts-wd-mac pc) 8 row (1- (ts-pr-columns pc)) ell pos limit env))
   (ts-ms-row-entry pc (1+ row) ell pos limit env))
 :hints (("Goal" :cases ((equal pc 55) (< row 63))
    :in-theory (union-theories '(ts-wd-mac ts-pr-columns ts-mc-columns ts-ms-row-entry ts-mc-aligned-p ts-mc-coordinate integer-range-p unsigned-byte-p member-equal
     (:e expt) (:e member-equal) (:e binary-+) (:e unary--) (:e car) (:e cdr) (:e consp) car-cons cdr-cons (:e equal) (:e <)) (theory 'minimal-theory))
    :use ((:instance ts-ms-row-range (n 1)))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ms-first-window-in-a-traversed-row
 (implies (and (posp n) (ts-ms-live n mac chunks prior)) (consp chunks))
 :hints (("Goal" :use (ts-ms-live-head) :in-theory (theory 'minimal-theory)))))
(local (defthmd ts-ms-width-positive
 (posp (ts-pr-columns pc)) :hints (("Goal" :in-theory (enable ts-pr-columns)))))
(local (defthmd ts-ms-rows-live-head
 (let ((width (ts-pr-columns pc)))
 (implies (and (posp n) (ts-ms-rows-live n pc rows prior))
   (and (consp rows) (consp (car rows))
      (ts-ms-live width (ts-wd-mac pc) (car rows) prior)
      (ts-ms-rows-live (1- n) pc (cdr rows) (ts-src-after width (car rows) prior)))))
 :hints (("Goal" :use (ts-ms-width-positive (:instance ts-ms-first-window-in-a-traversed-row (n (ts-pr-columns pc)) (mac (ts-wd-mac pc)) (chunks (car rows))))
    :expand ((ts-ms-rows-live n pc rows prior))
    :in-theory (union-theories '(ts-ms-width-positive posp natp zp) (theory 'minimal-theory))))))
(local (defthmd ts-ms-one-row-supplies-the-next-matrix-entry
 (let* ((width (ts-pr-columns pc)) (after (ts-src-after width (car rows) prior)))
  (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
     (posp n) (natp row) (<= (+ n row) 64) (ts-ms-rows-live n pc rows prior)
     (ts-ms-row-entry pc row ell pos limit (ts-qn-env (ts-ms-row-pin rows next) prior)))
   (and (ts-src-windows-p width pc ell row 0 (car rows) prior)
        (ts-ms-row-entry pc (1+ row) ell pos limit (ts-qn-env (ts-ms-row-pin (cdr rows) next) after)))))
 :hints (("Goal" :use (ts-ms-rows-live-head ts-ms-row-range ts-ms-row-domain
      (:instance ts-ms-one-row-entry-determines-all-sixty-four-or-one-hundred-seventy-two-multiply-adds
        (chunks (car rows)) (next (ts-ms-row-pin (cdr rows) next)))
      (:instance ts-ms-each-completed-row-aligns-the-next
        (env (ts-qn-env (ts-ms-row-pin (cdr rows) next) (ts-src-after (ts-pr-columns pc) (car rows) prior)))))
    :in-theory (union-theories '(ts-ms-row-entry ts-ms-row-pin ts-ms-pin) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-ms-a-reached-matrix-entry-determines-every-remaining-row-schedule
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
     (natp n) (natp row) (<= (+ n row) 64) (ts-ms-rows-live n pc rows prior)
     (ts-ms-row-entry pc row ell pos limit (ts-qn-env (ts-ms-row-pin rows next) prior)))
   (and (ts-src-rows-p n row pc ell ram tape rows prior)
        (ts-ms-row-entry pc (+ n row) ell pos limit (ts-qn-env next (ts-wv-after n row pc ell ram tape rows prior)))))
 :hints (("Goal" :induct (ts-wv-after n row pc ell ram tape rows prior)
    :in-theory (union-theories '((:induction ts-wv-after) zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ms-one-row-supplies-the-next-matrix-entry ts-ms-row-range ts-ms-rows-live-head)
    :expand ((:free (n row) (ts-src-rows-p n row pc ell ram tape rows prior)) (:free (n row) (ts-wv-after n row pc ell ram tape rows prior)))
    :in-theory (union-theories '(ts-ms-row-state-agrees-with-the-count natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-src-rows-p ts-wv-after ts-ms-row-pin ts-ms-rows-live
      endp natp zp (:e zp) acl2::unicity-of-0 fix (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ms-last-mac-enters-the-division-sweep
 (implies (and (member-equal pc '(55 86))
      (ts-mc-aligned-p (ts-wd-mac pc) 8 63 (1- (ts-pr-columns pc)) ell pos limit env))
   (and (equal (ts-body-state env) (list 1 0 pc 0 0 0 0 ell pos limit))
        (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)))
 :hints (("Goal" :in-theory (union-theories '(member-equal ts-mc-aligned-p ts-mc-coordinate ts-wd-mac ts-pr-columns ts-mc-columns
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e endp) (:e binary-+) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock
 (let ((after (ts-wv-after 64 0 pc ell ram tape rows prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
    (ts-ms-rows-live 64 pc rows prior)
    (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-row-pin rows next) prior)))
   (and (ts-src-rows-p 64 0 pc ell ram tape rows prior)
        (equal (ts-body-state (ts-qn-env next after)) (list 1 0 pc 0 0 0 0 ell pos limit))
        (ts-iter-agrees-p nil (ts-qn-env next after)) (ts-iter-agrees-p t (ts-qn-env next after)))))
 :hints (("Goal" :use ((:instance ts-ms-a-reached-matrix-entry-determines-every-remaining-row-schedule (n 64) (row 0))
      (:instance ts-ms-last-mac-enters-the-division-sweep (env (ts-qn-env next (ts-wv-after 64 0 pc ell ram tape rows prior)))))
    :in-theory (union-theories '(ts-ms-row-entry (:e binary-+) (:e <) (:e equal) (:e natp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ms-complete-trained-projections-from-one-matrix-entry-and-one-matching-source-vector
 (let* ((cleared (ts-sscan-finish 64 clears prior)) (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
       (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior) (ts-src-input-vector-agrees-p pc cleared ram tape)
       (ts-ms-rows-live 64 pc rows cleared)
       (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit (ts-qn-env (ts-ms-row-pin rows next) cleared))
       (ts-pr-complete-p 64 0 pc scales products))
   (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)))
 :hints (("Goal" :use (ts-src-both-complete-output-projections-follow-from-one-matching-source-vector
      (:instance ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock (prior (ts-sscan-finish 64 clears prior))))
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
