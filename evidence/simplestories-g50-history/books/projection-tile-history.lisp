(in-package "SV")

(include-book "beat-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)
(include-book "centaur/sv/mods/lhs" :dir :system :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-tile-pin (key map k outs)
  (lhs-eval-zx (cadr (hons-get key map)) (nth k outs)))

(defund fq468-projection-tile-state (map k outs)
  (ftl-mk-st
   (fq468-projection-tile-pin 'busy map k outs)
   (fq468-projection-tile-pin 'slice map k outs)
   (fq468-projection-tile-pin 'beat-first map k outs)
   (fq468-projection-tile-pin 'beat-last map k outs)
   (fq468-projection-tile-pin 'op-valid map k outs)
   (fq468-projection-tile-pin 'op-row map k outs)
   (fq468-projection-tile-pin 'op-first map k outs)
   (fq468-projection-tile-pin 'op-last map k outs)
   (fq468-projection-tile-pin 'product-valid map k outs)
   (fq468-projection-tile-pin 'product-row map k outs)
   (fq468-projection-tile-pin 'product-first map k outs)
   (fq468-projection-tile-pin 'product-last map k outs)
   0
   (fq468-projection-tile-pin 'tail map k outs)
   (logext 16 (fq468-projection-tile-pin 'saved-activation map k outs))
   (logext 10 (fq468-projection-tile-pin 'saved-weight map k outs))
   (logext 26 (fq468-projection-tile-pin 'saved-product map k outs))
   nil nil nil 0 0 0 0 0))

(defund fq468-projection-tile-input (map k outs)
  (ftl-mk-in
   (fq468-projection-tile-pin 'kill map k outs)
   (fq468-projection-tile-pin 'begin map k outs)
   0
   (fq468-projection-tile-pin 'accept map k outs)
   (fq468-projection-tile-pin 'first map k outs)
   (fq468-projection-tile-pin 'last map k outs)
   (logext 16 (fq468-projection-tile-pin 'activation map k outs))
   (fq468-projection-tile-pin 'weights map k outs)
   0 0 0 0 (fq468-projection-tile-pin 'read map k outs) 0))

; Accumulator and metadata RAMs have independent write and read theorems.
; Their contents do not feed the issuing state or either arithmetic tag.
(defund fq468-projection-tile-project (st)
  (ftl-mk-st (ftl-busy st) (ftl-slice st) (ftl-bfirst st) (ftl-blast st)
             (ftl-opv st) (ftl-opg st) (ftl-opf st) (ftl-opl st)
             (ftl-pv st) (ftl-pg st) (ftl-pf st) (ftl-pl st)
             0 (ftl-tail st) (ftl-act st) (ftl-wq st) (ftl-pq st)
             nil nil nil 0 0 0 0 0))

(local (in-theory (disable ftl-mk-st ftl-mk-in ftl-next ftl-field-functions
                           ftl-kill ftl-begin ftl-read ftl-accept ftl-actin
                           ftl-weights ftl-first ftl-last pe-state)))

(defthm fq468-projection-tile-projected-step-is-sufficient
  (equal (fq468-projection-tile-project (ftl-next (fq468-projection-tile-project st) input))
         (fq468-projection-tile-project (ftl-next st input)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-tile-project) (ftl-next-functions)))))

(local (defthm fq468-projection-tile-projection-of-a-sample
  (equal (fq468-projection-tile-project (fq468-projection-tile-state map k outs))
         (fq468-projection-tile-state map k outs))
  :hints (("Goal" :in-theory (enable fq468-projection-tile-project fq468-projection-tile-state)))))

; One released clock uses a low sample, a rising sample and the next low
; sample. Kill and begin are sampled inputs in the transition.
(defund fq468-projection-tile-clock (map k outs)
  (and (equal (fq468-projection-tile-pin 'reset-n map k outs) 1)
       (equal (fq468-projection-tile-pin 'reset-n map (+ 1 k) outs) 1)
       (equal (fq468-projection-tile-pin 'reset-n map (+ 2 k) outs) 1)
       (equal (fq468-projection-tile-state map (+ 2 k) outs)
              (fq468-projection-tile-project
               (ftl-next (fq468-projection-tile-state map k outs)
                         (fq468-projection-tile-input map k outs))))))

(defun fq468-projection-tile-window (n k map outs)
  (if (zp n)
      t
    (and (fq468-projection-tile-window (1- n) k map outs)
         (fq468-projection-tile-clock map (+ k (* 2 (1- n))) outs))))

(defun fq468-projection-tile-history (n k map outs)
  (if (zp n)
      nil
    (cons (fq468-projection-tile-input map (+ k (* 2 (1- n))) outs)
          (fq468-projection-tile-history (1- n) k map outs))))

(defthm fq468-projection-tile-history-adds-the-next-clock
  (implies (natp n)
           (equal (fq468-projection-tile-history (+ 1 n) k map outs)
                  (cons (fq468-projection-tile-input map (+ k (* 2 n)) outs)
                        (fq468-projection-tile-history n k map outs))))
  :hints (("Goal" :expand ((fq468-projection-tile-history (+ 1 n) k map outs))))
  :rule-classes nil)

(defthm fq468-projection-tile-sampling-refines-the-arithmetic-prefix
  (implies (and (natp k) (natp n) (fq468-projection-tile-window n k map outs))
           (equal (fq468-projection-tile-state map (+ k (* 2 n)) outs)
                  (fq468-projection-tile-project
                   (pe-state (fq468-projection-tile-history n k map outs)
                             (fq468-projection-tile-state map k outs)))))
  :hints (("Goal" :induct (fq468-projection-tile-history n k map outs)
           :in-theory (enable pe-state fq468-projection-tile-clock))))

(defthm fq468-projection-tile-history-length
  (equal (len (fq468-projection-tile-history n k map outs)) (nfix n)))

(local (defthm fq468-projection-tile-history-splits-at-the-newest-clock
  (implies (posp n)
           (and (consp (fq468-projection-tile-history n k map outs))
                (equal (car (fq468-projection-tile-history n k map outs))
                       (fq468-projection-tile-input map (+ -2 k (* 2 n)) outs))
                (equal (cdr (fq468-projection-tile-history n k map outs))
                       (fq468-projection-tile-history (1- n) k map outs))))
  :hints (("Goal" :expand ((fq468-projection-tile-history n k map outs))))))

(local (defun fq468-projection-tile-history-nth-induct (index n)
  (if (or (zp index) (zp n)) nil
    (fq468-projection-tile-history-nth-induct (1- index) (1- n)))))

(defthm fq468-projection-tile-history-index-selects-its-clock
  (implies (and (natp index) (natp n) (< index n))
           (equal (nth index (fq468-projection-tile-history n k map outs))
                  (fq468-projection-tile-input map (+ k (* 2 (- (1- n) index))) outs)))
  :hints (("Goal" :induct (fq468-projection-tile-history-nth-induct index n))))

(defthm fq468-projection-tile-project-store-fields
  (let ((p (fq468-projection-tile-project st)))
    (and (equal (ftl-pv p) (ftl-pv st))
         (equal (ftl-pg p) (ftl-pg st))
         (equal (ftl-pf p) (ftl-pf st))
         (equal (ftl-pl p) (ftl-pl st))
         (equal (ftl-pq p) (ftl-pq st))))
  :hints (("Goal" :in-theory (enable fq468-projection-tile-project))))

(defund fq468-projection-tile-write-enabled (row map k outs)
  (let ((input (fq468-projection-tile-input map k outs))
        (st (fq468-projection-tile-state map k outs)))
    (and (equal (ftl-kill input) 0)
         (equal (ftl-begin input) 0)
         (equal (ftl-read input) 0)
         (ftl-acc-write-p row (ftl-kill input) (ftl-begin input) (ftl-read input)
                          (ftl-pv st) (ftl-pg st)))))

(local (defthm fq468-projection-tile-witness-supplies-the-product
  (let ((tag (pe-product-tag hist)) (st (pe-state hist initial)))
    (implies (and (pe-empty initial)
                  (ftl-acc-write-p row (ftl-kill input) (ftl-begin input) (ftl-read input)
                                   (ftl-pv st) (ftl-pg st)))
             (and (pe-witness tag (cdr hist))
                  (equal (cadr tag) row)
                  (equal (ftl-pf st) (ftl-first (caddr tag)))
                  (equal (ftl-pq st) (pe-product tag)))))
  :hints (("Goal"
           :use ((:instance pe-every-enabled-tile-effect-has-an-accepted-beat-and-row
                            (in input))
                 pe-the-issued-operands-and-pending-product-follow-the-beat-history-on-every-prefix)
           :in-theory (e/d (pe-product-inv ftl-acc-write-p)
                           (pe-tag ftl-next-functions logext))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-tile-ordinal-clock
  (implies (and (integerp ordinal) (integerp row) (integerp n)
                (equal (+ 1 ordinal row) (+ -1 n)))
           (equal (+ -4 k (* 2 n) (- (* 2 row)))
                  (+ k (* 2 ordinal))))
  :rule-classes nil))

(defthm fq468-projection-tile-witness-recovers-the-sampled-acceptance
  (implies (and (natp n)
                (pe-witness tag (cdr (fq468-projection-tile-history n k map outs))))
           (and (natp (cadr tag)) (< (cadr tag) 16)
                (natp (car tag))
                (equal (+ (car tag) (cadr tag) 2) n)
                (equal (caddr tag)
                       (fq468-projection-tile-input map (+ k (* 2 (car tag))) outs))
                (equal (ftl-accept (caddr tag)) 1)
                (not (ftl-clr (ftl-kill (caddr tag)) (ftl-begin (caddr tag))))))
  :hints (("Goal" :cases ((zp n))
           :use ((:instance fq468-projection-tile-history-index-selects-its-clock
                            (n (1- n)) (index (cadr tag)))
                 (:instance fq468-projection-tile-ordinal-clock
                            (ordinal (car tag)) (row (cadr tag))))
           :in-theory (e/d (pe-witness) (fq468-projection-tile-history-index-selects-its-clock))
           :do-not-induct t))
  :rule-classes nil)

; The transition hypotheses are provided by the physical RTL contacts.
; The earlier port record and its clock come from the accepted-beat history.
(defthm fq468-projection-tile-enabled-write-uses-its-original-signed-operands
  (let* ((final-clock (+ k (* 2 n)))
         (st (fq468-projection-tile-state map final-clock outs))
         (hist (fq468-projection-tile-history n k map outs))
         (tag (pe-product-tag hist))
         (ordinal (car tag))
         (source (fq468-projection-tile-input map (+ k (* 2 ordinal)) outs)))
    (implies (and (natp k) (natp n)
                  (pe-empty (fq468-projection-tile-state map k outs))
                  (fq468-projection-tile-window n k map outs)
                  (fq468-projection-tile-write-enabled row map final-clock outs))
             (and (natp row) (< row 16) (natp ordinal)
                  (equal (+ ordinal row 2) n)
                  (equal (ftl-accept source) 1)
                  (not (ftl-clr (ftl-kill source) (ftl-begin source)))
                  (equal (ftl-pf st) (ftl-first source))
                  (equal (ftl-pq st)
                         (ftl-mul (logext 10 (ftl-weight-row row (ftl-weights source)))
                                  (ftl-actin source))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-witness-supplies-the-product
                            (hist (fq468-projection-tile-history n k map outs))
                            (initial (fq468-projection-tile-state map k outs))
                            (input (fq468-projection-tile-input map (+ k (* 2 n)) outs)))
                 (:instance fq468-projection-tile-witness-recovers-the-sampled-acceptance
                            (tag (pe-product-tag (fq468-projection-tile-history n k map outs)))))
           :in-theory (e/d (fq468-projection-tile-write-enabled pe-product pe-weight-of)
                           (ftl-weight-row ftl-mul ftl-acc-write-p ftl-clr logext))
           :do-not-induct t))
  :rule-classes nil)

; This cut is one-way because adapter fault gating can suppress a tile issue.
; The two parent nets also feed the operand and stripe history proofs.
(defund fq468-projection-tile-parent-port (tile tile-map parent-map k outs)
  (let ((input (fq468-projection-tile-input tile-map k outs)))
    (implies (equal (ftl-accept input) 1)
             (and (equal (fq468-projection-tile-pin 'weight-take parent-map k outs) 1)
                  (equal (ftl-actin input)
                         (logext 16 (fq468-projection-tile-pin 'saved-word-seen parent-map k outs)))
                  (equal (ftl-weights input)
                         (loghead 160 (logtail (* 160 tile)
                                       (fq468-projection-tile-pin 'weight-word-seen parent-map k outs))))))))

(defun fq468-projection-tile-parent-window (n k tile tile-map parent-map outs)
  (if (zp n)
      t
    (and (fq468-projection-tile-parent-window (1- n) k tile tile-map parent-map outs)
         (fq468-projection-tile-parent-port tile tile-map parent-map (+ k (* 2 (1- n))) outs))))

(local (defthm fq468-projection-tile-parent-window-covers-an-earlier-clock
  (implies (and (natp n) (natp ordinal) (< ordinal n)
                (fq468-projection-tile-parent-window n k tile tile-map parent-map outs))
           (fq468-projection-tile-parent-port tile tile-map parent-map (+ k (* 2 ordinal)) outs))
  :hints (("Goal" :induct (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
           :expand ((fq468-projection-tile-parent-window n k tile tile-map parent-map outs))))
  :rule-classes nil))

(defthm fq468-projection-tile-enabled-write-uses-an-earlier-parent-admission
  (let* ((final-clock (+ k (* 2 n)))
         (st (fq468-projection-tile-state tile-map final-clock outs))
         (tag (pe-product-tag (fq468-projection-tile-history n k tile-map outs)))
         (ordinal (car tag))
         (source-clock (+ k (* 2 ordinal)))
         (activation (fq468-projection-tile-pin 'saved-word-seen parent-map source-clock outs))
         (stripe (fq468-projection-tile-pin 'weight-word-seen parent-map source-clock outs)))
    (implies (and (natp k) (natp n) (natp tile) (< tile 4)
                  (pe-empty (fq468-projection-tile-state tile-map k outs))
                  (fq468-projection-tile-window n k tile-map outs)
                  (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
                  (fq468-projection-tile-write-enabled row tile-map final-clock outs))
             (and (natp ordinal) (natp row) (< row 16)
                  (equal (+ ordinal row 2) n)
                  (equal (fq468-projection-tile-pin 'weight-take parent-map source-clock outs) 1)
                  (equal (ftl-pq st)
                         (ftl-mul (logext 10 (ftl-weight-row row (loghead 160 (logtail (* 160 tile) stripe))))
                                  (logext 16 activation))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-enabled-write-uses-its-original-signed-operands
                            (map tile-map))
                 (:instance fq468-projection-tile-parent-window-covers-an-earlier-clock
                            (ordinal (car (pe-product-tag
                                           (fq468-projection-tile-history n k tile-map outs))))))
           :in-theory (e/d (fq468-projection-tile-parent-port)
                           (ftl-weight-row ftl-mul loghead logtail logext))
           :do-not-induct t))
  :rule-classes nil)
