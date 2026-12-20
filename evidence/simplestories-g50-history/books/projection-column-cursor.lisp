(in-package "SV")

(include-book "projection-terminal-drain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-parent-takes-column (parent k outs)
  (equal (fq468-projection-tile-pin 'weight-take parent k outs) 1))

(defund fq468-projection-parent-column (parent k outs)
  (fq468-projection-tile-pin 'column parent k outs))

(defund fq468-projection-engine-column (engine k outs)
  (fq468-projection-tile-pin 'column engine k outs))

(defund fq468-projection-columns-open (parent adapter engine k outs)
  (and (equal (fq468-projection-tile-pin 'phase parent k outs) 3)
       (equal (fq468-projection-tile-pin 'phase adapter k outs) 2)
       (equal (fq468-projection-engine-phase engine k outs) 2)))

(defund fq468-projection-columns-have-rank (rank columns parent adapter engine k outs)
  (if (< rank columns)
      (and (fq468-projection-columns-open parent adapter engine k outs)
           (equal (fq468-projection-tile-pin 'columns parent k outs) columns)
           (equal (fq468-projection-tile-pin 'columns engine k outs) columns)
           (equal (fq468-projection-parent-column parent k outs) rank)
           (equal (fq468-projection-engine-column engine k outs) rank))
    (not (equal (fq468-projection-engine-phase engine k outs) 2))))

; Qualify the individual register equations in the live group epoch. An
; accepted nonterminal column increments both counters. Terminal acceptance
; wraps the parent, holds the engine at the last column and starts drain.
(defund fq468-projection-column-clock (parent adapter engine tile k outs)
  (let* ((next (+ 2 k))
         (pc (fq468-projection-parent-column parent k outs))
         (ec (fq468-projection-engine-column engine k outs))
         (columns (fq468-projection-tile-pin 'columns parent k outs))
         (phase (fq468-projection-engine-phase engine k outs))
         (in (fq468-projection-tile-input tile k outs))
         (take (fq468-projection-parent-takes-column parent k outs)))
    (and (equal (ftl-accept in) (if take 1 0))
         (implies (not (equal phase 2))
                  (and (not take) (not (equal (fq468-projection-engine-phase engine next outs) 2))))
         (implies (fq468-projection-columns-open parent adapter engine k outs)
                  (and (implies take
                                (and (equal (ftl-first in) (if (equal ec 0) 1 0))
                                     (equal (ftl-last in)
                                            (if (equal ec (1- (fq468-projection-tile-pin 'columns engine k outs)))
                                                1 0))))
                       (if (and take (equal pc (1- columns)))
                           (and (equal (fq468-projection-parent-column parent next outs) 0)
                                (equal (fq468-projection-engine-column engine next outs) ec)
                                (equal (fq468-projection-engine-phase engine next outs) 3)
                                (equal (fq468-projection-tile-pin 'phase adapter next outs) 3))
                         (and (fq468-projection-columns-open parent adapter engine next outs)
                              (equal (fq468-projection-tile-pin 'columns parent next outs) columns)
                              (equal (fq468-projection-tile-pin 'columns engine next outs)
                                     (fq468-projection-tile-pin 'columns engine k outs))
                              (equal (fq468-projection-parent-column parent next outs)
                                     (if take (+ 1 pc) pc))
                              (equal (fq468-projection-engine-column engine next outs)
                                     (if take (+ 1 ec) ec)))))))))

(defun fq468-projection-column-window (n k parent adapter engine tile outs)
  (if (zp n)
      t
    (and (fq468-projection-column-window (1- n) k parent adapter engine tile outs)
         (fq468-projection-column-clock parent adapter engine tile (+ k (* 2 (1- n))) outs))))

(defun fq468-projection-column-rank (n k parent outs)
  (if (zp n)
      0
    (+ (fq468-projection-column-rank (1- n) k parent outs)
       (if (fq468-projection-parent-takes-column parent (+ k (* 2 (1- n))) outs) 1 0))))

(local (in-theory (disable fq468-projection-tile-input ftl-field-functions ftl-accept ftl-first ftl-last)))

(local (defthm fq468-projection-column-rank-follows-one-clock
  (let* ((take (fq468-projection-parent-takes-column parent clock outs))
         (next-rank (if take (+ 1 rank) rank)))
    (implies (and (natp rank) (posp columns) (<= rank columns)
                  (fq468-projection-columns-have-rank rank columns parent adapter engine clock outs)
                  (fq468-projection-column-clock parent adapter engine tile clock outs))
             (and (<= next-rank columns)
                  (fq468-projection-columns-have-rank
                   next-rank columns parent adapter engine (+ 2 clock) outs))))
  :hints (("Goal" :in-theory (enable fq468-projection-columns-have-rank fq468-projection-column-clock)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-column-cursors-follow-the-same-accepted-rank
  (let ((rank (fq468-projection-column-rank n k parent outs)))
    (implies (and (natp n) (natp k) (posp columns)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs))
             (and (<= rank columns)
                  (fq468-projection-columns-have-rank rank columns parent adapter engine (+ k (* 2 n)) outs))))
  :hints (("Goal" :induct (fq468-projection-column-rank n k parent outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-column-rank-follows-one-clock
                            (rank (fq468-projection-column-rank (1- n) k parent outs))
                            (clock (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defthm fq468-projection-tile-takes-each-parent-column-with-the-exact-first-and-last
  (let* ((clock (+ k (* 2 n)))
         (rank (fq468-projection-column-rank n k parent outs))
         (take (fq468-projection-parent-takes-column parent clock outs))
         (in (fq468-projection-tile-input tile clock outs)))
    (implies (and (natp n) (natp k) (posp columns)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (fq468-projection-column-clock parent adapter engine tile clock outs))
             (and (equal (ftl-accept in) (if take 1 0))
                  (implies take
                           (and (< rank columns)
                                (equal (fq468-projection-parent-column parent clock outs) rank)
                                (equal (fq468-projection-engine-column engine clock outs) rank)
                                (equal (ftl-first in) (if (equal rank 0) 1 0))
                                (equal (ftl-last in) (if (equal rank (1- columns)) 1 0)))))))
  :hints (("Goal" :use fq468-projection-column-cursors-follow-the-same-accepted-rank
           :in-theory (e/d (fq468-projection-columns-have-rank fq468-projection-column-clock)
                           (fq468-projection-column-rank fq468-projection-column-window))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-terminal-column-acceptance-wraps-only-the-parent
  (let* ((clock (+ k (* 2 n)))
         (next (+ 2 clock))
         (rank (fq468-projection-column-rank n k parent outs))
         (in (fq468-projection-tile-input tile clock outs)))
    (implies (and (natp n) (natp k) (posp columns)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (fq468-projection-column-clock parent adapter engine tile clock outs)
                  (equal (ftl-accept in) 1) (equal (ftl-last in) 1))
             (and (equal rank (1- columns))
                  (equal (fq468-projection-parent-column parent next outs) 0)
                  (equal (fq468-projection-engine-column engine next outs) rank)
                  (equal (fq468-projection-engine-phase engine next outs) 3))))
  :hints (("Goal" :use (fq468-projection-column-cursors-follow-the-same-accepted-rank
                       fq468-projection-tile-takes-each-parent-column-with-the-exact-first-and-last)
           :in-theory (e/d (fq468-projection-columns-have-rank fq468-projection-column-clock)
                           (fq468-projection-column-rank fq468-projection-column-window))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-column-rank-adds-the-next-acceptance
  (implies (natp n)
           (equal (fq468-projection-column-rank (+ 1 n) k parent outs)
                  (+ (fq468-projection-column-rank n k parent outs)
                     (if (fq468-projection-parent-takes-column parent (+ k (* 2 n)) outs) 1 0))))
  :hints (("Goal" :expand ((fq468-projection-column-rank (+ 1 n) k parent outs))))
  :rule-classes nil)

(local (defthm fq468-projection-column-rank-never-decreases
  (implies (and (natp n) (natp earlier) (<= earlier n))
           (<= (fq468-projection-column-rank earlier k parent outs)
               (fq468-projection-column-rank n k parent outs)))
  :hints (("Goal" :induct (fq468-projection-column-rank n k parent outs)
           :expand ((fq468-projection-column-rank n k parent outs))))
  :rule-classes nil))

(defthm fq468-projection-column-window-covers-shorter-prefixes
  (implies (and (natp n) (natp earlier) (<= earlier n)
                (fq468-projection-column-window n k parent adapter engine tile outs))
           (fq468-projection-column-window earlier k parent adapter engine tile outs))
  :hints (("Goal" :induct (fq468-projection-column-window n k parent adapter engine tile outs)
           :in-theory (enable fq468-projection-column-window)))
  :rule-classes nil)

(defthm fq468-projection-column-window-covers-an-earlier-clock
  (implies (and (natp n) (natp earlier) (< earlier n)
                (fq468-projection-column-window n k parent adapter engine tile outs))
           (fq468-projection-column-clock parent adapter engine tile (+ k (* 2 earlier)) outs))
  :hints (("Goal" :induct (fq468-projection-column-window n k parent adapter engine tile outs)
           :expand ((fq468-projection-column-window n k parent adapter engine tile outs))))
  :rule-classes nil)

(local (defthm fq468-projection-earlier-terminal-would-have-completed-the-rank
  (let ((in (fq468-projection-tile-input tile (+ k (* 2 earlier)) outs)))
    (implies (and (natp n) (natp earlier) (< earlier n) (natp k) (posp columns)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (equal (ftl-accept in) 1) (equal (ftl-last in) 1))
             (<= columns (fq468-projection-column-rank n k parent outs))))
  :hints (("Goal"
           :use ((:instance fq468-projection-column-window-covers-shorter-prefixes)
                 (:instance fq468-projection-column-window-covers-an-earlier-clock)
                 (:instance fq468-projection-tile-takes-each-parent-column-with-the-exact-first-and-last
                            (n earlier))
                 (:instance fq468-projection-column-rank-adds-the-next-acceptance (n earlier))
                 (:instance fq468-projection-column-rank-never-decreases (earlier (+ 1 earlier))))
           :in-theory (disable fq468-projection-column-rank fq468-projection-column-window)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-incomplete-rank-has-no-earlier-terminal
  (implies (and (natp n) (natp earlier) (<= earlier n) (natp k) (posp columns)
                (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                (fq468-projection-column-window n k parent adapter engine tile outs)
                (< (fq468-projection-column-rank n k parent outs) columns))
           (fq468-projection-tile-no-earlier-terminal earlier k tile outs))
  :hints (("Goal" :induct (fq468-projection-tile-no-earlier-terminal earlier k tile outs)
           :in-theory (disable fq468-projection-column-rank fq468-projection-column-window))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-earlier-terminal-would-have-completed-the-rank
                            (earlier (1- earlier))))))
  :rule-classes nil))

(defthm fq468-projection-terminal-admission-is-the-first-terminal-in-its-group
  (let ((in (fq468-projection-tile-input tile (+ k (* 2 n)) outs)))
    (implies (and (natp n) (natp k) (posp columns)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (fq468-projection-column-clock parent adapter engine tile (+ k (* 2 n)) outs)
                  (equal (ftl-accept in) 1) (equal (ftl-last in) 1))
             (fq468-projection-tile-no-earlier-terminal n k tile outs)))
  :hints (("Goal"
           :use (fq468-projection-tile-takes-each-parent-column-with-the-exact-first-and-last
                 (:instance fq468-projection-incomplete-rank-has-no-earlier-terminal (earlier n)))
           :in-theory (disable fq468-projection-column-rank fq468-projection-column-window
                               fq468-projection-tile-no-earlier-terminal)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-preweight-column-clock (columns map k outs)
  (let ((next (+ 2 k))
        (start (fq468-projection-tile-pin 'column-start map k outs)))
    (if (equal start 1)
        (and (equal (fq468-projection-tile-pin 'column map next outs) 0)
             (equal (fq468-projection-tile-pin 'columns map next outs) columns))
      (and (equal (fq468-projection-tile-pin 'column map next outs)
                  (fq468-projection-tile-pin 'column map k outs))
           (equal (fq468-projection-tile-pin 'columns map next outs)
                  (fq468-projection-tile-pin 'columns map k outs))))))

(defun fq468-projection-preweight-column-window (n k columns map outs)
  (if (zp n)
      t
    (and (fq468-projection-preweight-column-window (1- n) k columns map outs)
         (fq468-projection-preweight-column-clock columns map (+ k (* 2 (1- n))) outs))))

(defun fq468-projection-preweight-column-started (n k map outs)
  (if (zp n)
      nil
    (or (equal (fq468-projection-tile-pin 'column-start map (+ k (* 2 (1- n))) outs) 1)
        (fq468-projection-preweight-column-started (1- n) k map outs))))

(local (defthm fq468-projection-preweight-keeps-column-zero-after-its-start
  (implies (and (natp n) (natp k)
                (fq468-projection-preweight-column-started n k map outs)
                (fq468-projection-preweight-column-window n k columns map outs))
           (and (equal (fq468-projection-tile-pin 'column map (+ k (* 2 n)) outs) 0)
                (equal (fq468-projection-tile-pin 'columns map (+ k (* 2 n)) outs) columns)))
  :hints (("Goal" :induct (fq468-projection-preweight-column-started n k map outs)
           :in-theory (enable fq468-projection-preweight-column-clock)))
  :rule-classes nil))

; The stream start and descriptor latch can occur on different clocks.
; The common observed weight phase begins with both saved cursors at zero.
(defthm fq468-projection-open-group-inherits-column-zero-from-both-starts
  (let ((clock (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (posp columns)
                  (fq468-projection-preweight-column-started n k parent outs)
                  (fq468-projection-preweight-column-started n k engine outs)
                  (fq468-projection-preweight-column-window n k columns parent outs)
                  (fq468-projection-preweight-column-window n k columns engine outs)
                  (fq468-projection-columns-open parent adapter engine clock outs))
             (fq468-projection-columns-have-rank 0 columns parent adapter engine clock outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-preweight-keeps-column-zero-after-its-start (map parent))
                 (:instance fq468-projection-preweight-keeps-column-zero-after-its-start (map engine)))
           :in-theory (e/d (fq468-projection-columns-have-rank fq468-projection-parent-column
                            fq468-projection-engine-column)
                           (fq468-projection-preweight-column-started fq468-projection-preweight-column-window))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-ranked-final-column-supplies-the-drain-origin
  (let ((clock (+ k (* 2 terminal))))
    (implies (and (natp k) (natp n) (natp terminal) (posp columns) (< terminal n)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (equal (fq468-projection-column-rank terminal k parent outs) (1- columns))
                  (fq468-projection-parent-takes-column parent clock outs))
             (and (equal (fq468-projection-engine-phase engine clock outs) 2)
                  (equal (ftl-accept (fq468-projection-tile-input tile clock outs)) 1)
                  (equal (ftl-last (fq468-projection-tile-input tile clock outs)) 1)
                  (fq468-projection-tile-no-earlier-terminal terminal k tile outs))))
  :hints (("Goal"
           :use ((:instance fq468-projection-column-window-covers-shorter-prefixes (earlier terminal))
                 (:instance fq468-projection-column-window-covers-an-earlier-clock (earlier terminal))
                 (:instance fq468-projection-column-cursors-follow-the-same-accepted-rank (n terminal))
                 (:instance fq468-projection-tile-takes-each-parent-column-with-the-exact-first-and-last
                            (n terminal))
                 (:instance fq468-projection-terminal-admission-is-the-first-terminal-in-its-group (n terminal)))
           :in-theory (e/d (fq468-projection-columns-have-rank fq468-projection-columns-open)
                           (fq468-projection-column-window fq468-projection-column-rank
                            fq468-projection-tile-no-earlier-terminal))
           :do-not-induct t))
  :rule-classes nil)
