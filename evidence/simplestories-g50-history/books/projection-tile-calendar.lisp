(in-package "SV")

(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; These are the clocks strictly after acceptance through the issue of
; the watched row. A later acceptance can overlap the product capture.
(defun fq468-projection-tile-continues-the-beat (rows age k map outs)
  (if (zp rows)
      t
    (let ((in (fq468-projection-tile-input map (+ k (* 2 (+ age rows))) outs)))
      (and (fq468-projection-tile-continues-the-beat (1- rows) age k map outs)
           (equal (ftl-accept in) 0)
           (not (ftl-clr (ftl-kill in) (ftl-begin in)))))))

(local (in-theory
        (disable fq468-projection-tile-history ftl-field-functions ftl-kill
                 ftl-begin ftl-first ftl-last ftl-accept ftl-read ftl-clr
                 ftl-mk-st ftl-mk-in ftl-mul logext loghead logtail
                 pe-state ftl-next fq468-projection-tile-window)))

(defthm fq468-projection-tile-admitted-beat-issues-its-watched-row
  (let* ((source (fq468-projection-tile-input map (+ k (* 2 age)) outs))
         (hist (fq468-projection-tile-history (+ 1 age row) k map outs)))
    (implies (and (natp age) (natp row) (< row 16)
                  (equal (ftl-accept source) 1)
                  (not (ftl-clr (ftl-kill source) (ftl-begin source)))
                  (fq468-projection-tile-continues-the-beat row age k map outs))
             (equal (pe-tag hist) (list age row source))))
  :hints (("Goal" :induct (fq468-projection-tile-continues-the-beat row age k map outs)
           :in-theory (enable pe-tag-step pe-continued))
          ("Subgoal *1/1"
           :use ((:instance fq468-projection-tile-history-adds-the-next-clock (n age))))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-tile-history-adds-the-next-clock (n (+ age row))))))
  :rule-classes nil)

(local (defthm fq468-projection-tile-product-tag-after-capture
  (let ((in (fq468-projection-tile-input map (+ k (* 2 n)) outs)))
    (implies (and (natp n) (not (ftl-clr (ftl-kill in) (ftl-begin in))))
             (equal (pe-product-tag (fq468-projection-tile-history (+ 1 n) k map outs))
                    (pe-tag (fq468-projection-tile-history n k map outs)))))
  :hints (("Goal" :use fq468-projection-tile-history-adds-the-next-clock
           :in-theory (e/d (pe-product-tag) (pe-tag))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-tile-product-tag-identifies-the-sampled-flops
  (let* ((initial (fq468-projection-tile-state map k outs))
         (st (fq468-projection-tile-state map (+ k (* 2 n)) outs))
         (hist (fq468-projection-tile-history n k map outs))
         (tag (pe-product-tag hist)))
    (implies (and (natp k) (natp n) (pe-empty initial)
                  (fq468-projection-tile-window n k map outs) tag)
             (and (equal (ftl-pv st) 1)
                  (equal (ftl-pg st) (cadr tag))
                  (equal (ftl-pf st) (ftl-first (caddr tag)))
                  (equal (ftl-pl st) (ftl-last (caddr tag))))))
  :hints (("Goal"
           :use ((:instance pe-the-issued-operands-and-pending-product-follow-the-beat-history-on-every-prefix
                            (hist (fq468-projection-tile-history n k map outs))
                            (initial (fq468-projection-tile-state map k outs))))
           :in-theory (e/d (pe-product-inv) (pe-tag))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-tile-surviving-admission-writes-at-the-row-clock
  (let* ((source (fq468-projection-tile-input map (+ k (* 2 age)) outs))
         (capture (fq468-projection-tile-input map (+ k (* 2 (+ 1 age row))) outs))
         (retire (+ 2 age row))
         (clock (+ k (* 2 retire)))
         (write (fq468-projection-tile-input map clock outs))
         (st (fq468-projection-tile-state map clock outs))
         (hist (fq468-projection-tile-history retire k map outs)))
    (implies (and (natp k) (natp age) (natp row) (< row 16)
                  (pe-empty (fq468-projection-tile-state map k outs))
                  (fq468-projection-tile-window retire k map outs)
                  (equal (ftl-accept source) 1)
                  (not (ftl-clr (ftl-kill source) (ftl-begin source)))
                  (fq468-projection-tile-continues-the-beat row age k map outs)
                  (not (ftl-clr (ftl-kill capture) (ftl-begin capture)))
                  (equal (ftl-kill write) 0)
                  (equal (ftl-begin write) 0)
                  (equal (ftl-read write) 0))
             (and (equal (pe-product-tag hist) (list age row source))
                  (fq468-projection-tile-write-enabled row map clock outs)
                  (equal (ftl-pf st) (ftl-first source))
                  (equal (ftl-pl st) (ftl-last source)))))
  :hints (("Goal"
           :use (fq468-projection-tile-admitted-beat-issues-its-watched-row
                 (:instance fq468-projection-tile-product-tag-after-capture (n (+ 1 age row)))
                 (:instance fq468-projection-tile-product-tag-identifies-the-sampled-flops
                            (n (+ 2 age row))))
           :in-theory (e/d (fq468-projection-tile-write-enabled ftl-acc-write-p ftl-clr)
                           (pe-tag))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
