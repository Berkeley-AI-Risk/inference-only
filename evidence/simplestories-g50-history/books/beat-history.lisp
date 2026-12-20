(in-package "SV")
(include-book "ftl-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; HIST is newest first. A tag records the original accepted beat's clock
; ordinal (from zero), the row within that beat, and the original port record.
; Neither the selector nor the ordinal reads a tile register.
(defund pe-continued (tag) (and (consp tag) (< (cadr tag) 15)))
(defund pe-tag-step (in ordinal old)
  (cond ((ftl-clr (ftl-kill in) (ftl-begin in)) nil)
        ((equal (ftl-accept in) 1) (list ordinal 0 in))
        ((pe-continued old) (list (car old) (+ 1 (cadr old)) (caddr old)))
        (t nil)))
(defun pe-tag (hist)
  (and (consp hist) (pe-tag-step (car hist) (len (cdr hist)) (pe-tag (cdr hist)))))
(defund pe-product-tag (hist)
  (and (consp hist) (not (ftl-clr (ftl-kill (car hist)) (ftl-begin (car hist))))
       (pe-tag (cdr hist))))
(defun pe-state (hist initial)
  (if (atom hist) initial (ftl-next (pe-state (cdr hist) initial) (car hist))))
(defund pe-empty (st)
  (and (equal (ftl-busy st) 0) (equal (ftl-opv st) 0) (equal (ftl-pv st) 0)))

(defun pe-tail (row weights)
  (if (zp row) (loghead 150 (logtail 10 weights))
    (loghead 140 (logtail 10 (pe-tail (1- row) weights)))))
(defund pe-weight (row weights)
  (logext 10 (loghead 10 (if (zp row) weights (pe-tail (1- row) weights)))))
(defund pe-weight-of (tag)
  (pe-weight (cadr tag) (ftl-weights (caddr tag))))
(defund pe-product (tag)
  (ftl-mul (pe-weight-of tag) (ftl-actin (caddr tag))))
(defund pe-witness (tag hist)
  (and (consp tag) (natp (car tag)) (natp (cadr tag)) (< (cadr tag) 16)
       (equal (+ (car tag) (cadr tag) 1) (len hist))
       (equal (nth (cadr tag) hist) (caddr tag))
       (equal (ftl-accept (caddr tag)) 1)
       (not (ftl-clr (ftl-kill (caddr tag)) (ftl-begin (caddr tag))))))

(local (in-theory (disable ftl-field-functions ftl-weights ftl-first ftl-last ftl-actin ftl-accept
   ftl-kill ftl-begin ftl-read ftl-issue ftl-clr ftl-next pe-continued pe-tag-step pe-product-tag
   pe-state pe-tag pe-tail pe-weight pe-weight-of pe-product pe-witness integer-listp)))
(local (defthm pe-step-witness
  (let ((tag (pe-tag-step in (len hist) old)))
    (implies (and (or (not old) (pe-witness old hist)) tag) (pe-witness tag (cons in hist))))
  :hints (("Goal" :in-theory (enable pe-tag-step pe-continued pe-witness nth) :do-not-induct t))))
(defthm pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat
  (implies (pe-tag hist) (pe-witness (pe-tag hist) hist))
  :hints (("Goal" :induct (len hist) :in-theory (enable pe-tag))))
(local (defthm pe-counter
  (implies (and (natp row) (< row 14)) (equal (loghead 4 (+ 2 row)) (+ 2 row)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))))
(local (defthm pe-tail-step
  (implies (natp row)
    (equal (pe-tail (+ 1 row) w) (loghead 140 (logtail 10 (pe-tail row w)))))
  :hints (("Goal" :expand (pe-tail (+ 1 row) w)))))
(local (defthm pe-weight-step
  (implies (natp row)
    (equal (pe-weight (+ 1 row) w) (logext 10 (loghead 10 (pe-tail row w)))))
  :hints (("Goal" :in-theory (enable pe-weight)))))
(local (defthm pe-first-weight
  (and (equal (pe-weight 0 w) (logext 10 (loghead 10 w)))
       (equal (pe-tail 0 w) (loghead 150 (logtail 10 w))))
  :hints (("Goal" :in-theory (enable pe-weight pe-tail)))))
(defund pe-issue-inv (st tag)
  (and (equal (ftl-opv st) (if tag 1 0))
       (equal (ftl-busy st) (if (pe-continued tag) 1 0))
       (implies tag
        (and (natp (cadr tag)) (< (cadr tag) 16)
             (equal (ftl-opg st) (cadr tag))
             (equal (ftl-opf st) (ftl-first (caddr tag)))
             (equal (ftl-opl st) (ftl-last (caddr tag)))
             (equal (ftl-act st) (ftl-actin (caddr tag)))
             (equal (ftl-wq st) (pe-weight-of tag))))
       (implies (pe-continued tag)
        (and (equal (ftl-slice st) (+ 1 (cadr tag)))
             (equal (ftl-bfirst st) (ftl-first (caddr tag)))
             (equal (ftl-blast st) (ftl-last (caddr tag)))
             (equal (ftl-tail st) (pe-tail (cadr tag) (ftl-weights (caddr tag))))))))
(defund pe-product-inv (st tag)
  (and (equal (ftl-pv st) (if tag 1 0))
       (implies tag
        (and (equal (ftl-pg st) (cadr tag)) (equal (ftl-pq st) (pe-product tag))
             (equal (ftl-pf st) (ftl-first (caddr tag)))
             (equal (ftl-pl st) (ftl-last (caddr tag)))))))

(local (defthm pe-issue-step
  (implies (pe-issue-inv st tag)
           (pe-issue-inv (ftl-next st in) (pe-tag-step in ordinal tag)))
  :hints (("Goal" :cases ((ftl-clr (ftl-kill in) (ftl-begin in)) (equal (ftl-accept in) 1)
                          (pe-continued tag) (equal (cadr tag) 14))
           :in-theory (enable pe-issue-inv pe-continued pe-weight-of pe-tag-step ftl-issue ftl-clr)
           :do-not-induct t)) :rule-classes nil))
(local (defthm pe-product-step
  (implies (pe-issue-inv st tag)
           (pe-product-inv (ftl-next st in) (and (not (ftl-clr (ftl-kill in) (ftl-begin in))) tag)))
  :hints (("Goal" :in-theory (e/d (pe-issue-inv pe-product-inv pe-product) (ftl-mul)) :do-not-induct t))
  :rule-classes nil))
(defthm pe-the-issued-operands-and-pending-product-follow-the-beat-history-on-every-prefix
  (implies (pe-empty initial)
    (and (pe-issue-inv (pe-state hist initial) (pe-tag hist))
         (pe-product-inv (pe-state hist initial) (pe-product-tag hist))))
  :hints (("Goal" :induct (len hist) :in-theory (enable pe-tag pe-product-tag pe-state))
          ("Subgoal *1/1" :use ((:instance pe-issue-step (st (pe-state (cdr hist) initial))
                                (tag (pe-tag (cdr hist))) (in (car hist)) (ordinal (len (cdr hist))))
                               (:instance pe-product-step (st (pe-state (cdr hist) initial))
                                (tag (pe-tag (cdr hist))) (in (car hist)))))
          ("Subgoal *1/2" :in-theory (enable pe-tag pe-product-tag pe-state pe-issue-inv pe-product-inv pe-continued pe-empty)))
  :rule-classes nil)
(defthm pe-every-enabled-tile-effect-has-an-accepted-beat-and-row
  (let* ((st (pe-state hist initial)) (next (ftl-next st in))
         (op (pe-tag hist)) (prod (pe-product-tag hist))
         (store (ftl-acc-write-p row (ftl-kill in) (ftl-begin in) (ftl-read in) (ftl-pv st) (ftl-pg st))))
    (implies (pe-empty initial)
      (and (implies (equal (ftl-opv st) 1)
                    (and (pe-witness op hist) (equal (ftl-pq next) (pe-product op))))
           (implies store
                    (and (pe-witness prod (cdr hist)) (equal row (cadr prod))
                         (equal (ftl-pq st) (pe-product prod))
                         (implies (and (natp row) (< row (len (ftl-acc st))))
                           (equal (nth row (ftl-acc next))
                                  (logext 35 (ftl-sum (ftl-first (caddr prod))
                                                     (pe-product prod) (nth row (ftl-acc st)))))))))))
  :hints (("Goal" :use (pe-the-issued-operands-and-pending-product-follow-the-beat-history-on-every-prefix
                        pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat
                        (:instance pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat (hist (cdr hist))))
           :in-theory (e/d (pe-issue-inv pe-product-inv pe-product pe-product-tag ftl-acc-write-p ftl-next-acc-entry)
                           (ftl-acc-next-list ftl-mul ftl-sum pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat))
           :do-not-induct t)) :rule-classes nil)

; The barrel shifts in the tile must select the row's original ten bits.
(defthm pe-weight-is-the-original-signed-row
  (implies (and (natp row) (< row 16))
           (equal (pe-weight row weights) (logext 10 (ftl-weight-row row weights))))
  :hints (("Goal" :cases ((equal row 0) (equal row 1) (equal row 2) (equal row 3) (equal row 4) (equal row 5) (equal row 6) (equal row 7) (equal row 8) (equal row 9) (equal row 10) (equal row 11) (equal row 12) (equal row 13) (equal row 14))
           :in-theory (enable pe-weight pe-tail ftl-weight-row)
           :do-not-induct t)))

(defthm pe-each-new-issue-loads-its-own-accepted-activation-and-signed-row
  (let* ((st (pe-state hist initial)) (next (ftl-next st in))
         (new-hist (cons in hist)) (tag (pe-tag new-hist)))
    (implies (and (pe-empty initial)
                  (equal (ftl-issue (ftl-kill in) (ftl-begin in) (ftl-accept in) (ftl-busy st)) 1))
             (and (pe-witness tag new-hist)
                  (equal (ftl-opg next) (cadr tag))
                  (equal (ftl-act next) (ftl-actin (caddr tag)))
                  (equal (ftl-wq next)
                         (logext 10 (ftl-weight-row (cadr tag) (ftl-weights (caddr tag))))))))
  :hints (("Goal" :use ((:instance pe-the-issued-operands-and-pending-product-follow-the-beat-history-on-every-prefix
                                   (hist (cons in hist)))
                        (:instance pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat
                                   (hist (cons in hist))))
           :expand (pe-state (cons in hist) initial)
           :in-theory (e/d (pe-issue-inv pe-weight-of ftl-issue ftl-clr)
                           (pe-the-tile-issue-tag-identifies-the-exact-earlier-accepted-beat
                            ftl-weight-row))
           :do-not-induct t)) :rule-classes nil)

