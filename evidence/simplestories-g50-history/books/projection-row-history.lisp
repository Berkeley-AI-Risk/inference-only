(in-package "SV")

(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-row-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-row-cell (row map k outs)
  (4vec-part-select (* 35 (- 15 row)) 35
                   (fq468-projection-tile-pin 'accumulator-bank map k outs)))

(defund fq468-projection-row-cell-clock (row map k outs)
  (let* ((old (fq468-projection-row-cell row map k outs))
         (new (fq468-projection-row-cell row map (+ 2 k) outs))
         (st (fq468-projection-tile-state map k outs)))
    (if (fq468-projection-tile-write-enabled row map k outs)
        (and (or (equal (ftl-pf st) 1) (integerp old))
             (equal new (loghead 35 (+ (ftl-pq st)
                                       (if (equal (ftl-pf st) 1) 0 (logext 35 old))))))
      (equal new old))))

(defun fq468-projection-row-cell-window (n k row map outs)
  (if (zp n)
      t
    (and (fq468-projection-row-cell-window (1- n) k row map outs)
         (fq468-projection-row-cell-clock row map (+ k (* 2 (1- n))) outs))))

; A watched write records only the parent operands and the overwrite flag.
; Its address is the watched tile row. The list ranks the writes to that
; row, newest first, omitting clocks with no write.
(defund fq468-projection-row-effect (age k row tile-map parent-map outs)
  (let ((clock (+ k (* 2 age))))
    (and (fq468-projection-tile-write-enabled row tile-map clock outs)
         (let* ((tag (pe-product-tag (fq468-projection-tile-history age k tile-map outs)))
                (accepted (+ k (* 2 (car tag))))
                (act (fq468-projection-tile-pin 'saved-word-seen parent-map accepted outs))
                (stripe (fq468-projection-tile-pin 'weight-word-seen parent-map accepted outs))
                (st (fq468-projection-tile-state tile-map clock outs)))
           (list (logext 16 act) stripe (equal (ftl-pf st) 1))))))

(defun fq468-projection-row-effects (n k row tile-map parent-map outs)
  (if (zp n)
      nil
    (let* ((prior (fq468-projection-row-effects (1- n) k row tile-map parent-map outs))
           (effect (fq468-projection-row-effect (1- n) k row tile-map parent-map outs)))
      (if effect (cons effect prior) prior))))

(defun fq468-projection-fold-row-effects (effects row stale)
  (if (endp effects)
      stale
    (fq468-projection-column-commit
     (caar effects) (cadar effects) row
     (fq468-projection-fold-row-effects (cdr effects) row stale) (caddar effects))))

(local (in-theory
        (disable fq468-projection-tile-pin fq468-projection-tile-state ftl-field-functions
                 ftl-mul ftl-weight-row acl2::ssv-w10 logext loghead logtail)))

(local (defthm fq468-projection-row-bits-are-loghead-logtail
  (implies (natp bit)
           (equal (acl2::ssv-bits stripe bit 10) (loghead 10 (logtail bit stripe))))
  :hints (("Goal" :in-theory (enable acl2::ssv-bits bitops::expt-2-is-ash logtail)))))

; Check all ten-bit encodings in ACL2, as in the packed-word proof.
(local (defun fq468-projection-check-signed-w10 (n)
  (if (zp n)
      t
    (and (equal (acl2::ssv-signed (1- n) 10) (logext 10 (1- n)))
         (fq468-projection-check-signed-w10 (1- n))))))

(local (defthm fq468-projection-check-signed-w10-at-index
  (implies (and (natp n) (natp x) (< x n) (fq468-projection-check-signed-w10 n))
           (equal (acl2::ssv-signed x 10) (logext 10 x)))
  :hints (("Goal" :induct (fq468-projection-check-signed-w10 n)
           :in-theory (disable acl2::ssv-signed)))))

(local (assert-event (fq468-projection-check-signed-w10 1024)))

(local (defthm fq468-projection-signed-w10-is-a-logext
  (implies (natp bit)
           (equal (acl2::ssv-signed (acl2::ssv-bits stripe bit 10) 10)
                  (logext 10 (loghead 10 (logtail bit stripe)))))
  :hints (("Goal" :in-theory (e/d (unsigned-byte-p integer-range-p)
                                 (acl2::ssv-signed logext fq468-projection-check-signed-w10
                                  fq468-projection-check-signed-w10-at-index
                                  bitops::unsigned-byte-p-of-loghead))
           :use ((:instance fq468-projection-check-signed-w10-at-index
                            (x (loghead 10 (logtail bit stripe))) (n 1024))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (acl2::size 10) (acl2::size1 10) (acl2::i (logtail bit stripe))))))
  :rule-classes nil))

(local (defthm fq468-projection-tile-row-number-is-the-stripe-row
  (implies (and (natp tile) (natp row) (< row 16))
           (equal (logext 10 (ftl-weight-row row (loghead 160 (logtail (* 160 tile) stripe))))
                  (acl2::ssv-w10 stripe (+ (* 16 tile) row))))
  :hints (("Goal" :in-theory (enable acl2::ssv-w10 ftl-weight-row)
           :use ((:instance fq468-projection-signed-w10-is-a-logext
                            (bit (* 10 (+ (* 16 tile) row)))))))))

(local (defthm fq468-projection-row-product-is-exact
  (implies (and (signed-byte-p 16 x) (natp global-row))
           (equal (ftl-mul (acl2::ssv-w10 stripe global-row) x)
                  (* x (acl2::ssv-w10 stripe global-row))))
  :hints (("Goal" :in-theory (enable ftl-mul acl2::logext-identity acl2::ssv-w10)
           :use ((:instance fq468-projection-product-fits-the-tile-register (row global-row))
                 (:instance fq468-projection-signed-w10-is-a-logext (bit (* 10 global-row))))))))

(local (defthm fq468-projection-row-clock-applies-the-parent-operands
  (let* ((clock (+ k (* 2 age)))
         (effect (fq468-projection-row-effect age k row tile-map parent-map outs))
         (old (logext 35 (fq468-projection-row-cell row tile-map clock outs))))
    (implies (and (natp k) (natp age) (natp tile) (< tile 4)
                  (pe-empty (fq468-projection-tile-state tile-map k outs))
                  (fq468-projection-tile-window age k tile-map outs)
                  (fq468-projection-tile-parent-window age k tile tile-map parent-map outs)
                  (fq468-projection-row-cell-clock row tile-map clock outs))
             (equal (logext 35 (fq468-projection-row-cell row tile-map (+ 2 clock) outs))
                    (if effect
                        (fq468-projection-column-commit (car effect) (cadr effect) (+ (* 16 tile) row)
                                                       old (caddr effect))
                      old))))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-enabled-write-uses-an-earlier-parent-admission (n age)))
           :in-theory (enable fq468-projection-row-cell-clock fq468-projection-row-effect
                              fq468-projection-column-commit)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-row-cell-folds-its-ordered-writes
  (implies (and (natp n) (natp k) (natp tile) (< tile 4)
                (pe-empty (fq468-projection-tile-state tile-map k outs))
                (fq468-projection-tile-window n k tile-map outs)
                (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
                (fq468-projection-row-cell-window n k row tile-map outs))
           (equal (logext 35 (fq468-projection-row-cell row tile-map (+ k (* 2 n)) outs))
                  (fq468-projection-fold-row-effects
                   (fq468-projection-row-effects n k row tile-map parent-map outs)
                   (+ (* 16 tile) row) (logext 35 (fq468-projection-row-cell row tile-map k outs)))))
  :hints (("Goal" :induct (fq468-projection-row-effects n k row tile-map parent-map outs)
           :in-theory (disable fq468-projection-column-commit))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-row-clock-applies-the-parent-operands (age (1- n)))))
          ("Subgoal *1/3"
           :use ((:instance fq468-projection-row-clock-applies-the-parent-operands (age (1- n)))))))

; The complete column list is a separate control obligation. Its initial
; overwrite makes the observed dot independent of the old bank cell.
(defun fq468-projection-column-effects (xs stripes first)
  (if (endp xs)
      nil
    (append (fq468-projection-column-effects (cdr xs) (cdr stripes) nil)
            (list (list (car xs) (car stripes) first)))))

(local (defthm fq468-projection-fold-row-appended-effects
  (equal (fq468-projection-fold-row-effects (append later earlier) row stale)
         (fq468-projection-fold-row-effects
          later row (fq468-projection-fold-row-effects earlier row stale)))
  :hints (("Goal" :induct (append later earlier)))))

(local (defthm fq468-projection-fold-column-effects
  (equal (fq468-projection-fold-row-effects (fq468-projection-column-effects xs stripes first) row stale)
         (fq468-projection-commit-row xs stripes row stale first))
  :hints (("Goal" :induct (fq468-projection-commit-row xs stripes row stale first)))))

(defund fq468-projection-row-dot-read (row map k outs)
  (and (equal (fq468-projection-tile-pin 'read map k outs) 1)
       (equal (fq468-projection-tile-pin 'read-row map k outs) row)
       (equal (fq468-projection-tile-pin 'dot map (+ 2 k) outs)
              (fq468-projection-row-cell row map k outs))))

(defthm fq468-projection-row-registered-dot-matches-the-complete-model-fold
  (let ((clock (+ k (* 2 n)))
        (global-row (+ (* 16 tile) row)))
    (implies (and (natp k) (natp n) (natp tile) (< tile 4) (natp row) (< row 16)
                  (pe-empty (fq468-projection-tile-state tile-map k outs))
                  (fq468-projection-tile-window n k tile-map outs)
                  (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
                  (fq468-projection-row-cell-window n k row tile-map outs)
                  (fq468-projection-row-dot-read row tile-map clock outs)
                  (equal (fq468-projection-row-effects n k row tile-map parent-map outs)
                         (fq468-projection-column-effects xs stripes t))
                  (equal (len xs) 256)
                  (equal (len stripes) 256)
                  (fq468-projection-a16-list-p xs))
             (equal (logext 35 (fq468-projection-tile-pin 'dot tile-map (+ 2 clock) outs))
                    (acl2::ssv-dot xs stripes global-row))))
  :hints (("Goal"
           :use ((:instance fq468-projection-first-to-last-commits-equal-the-model-dot
                            (row (+ (* 16 tile) row))
                            (stale (logext 35 (fq468-projection-row-cell row tile-map k outs)))))
           :in-theory (e/d (fq468-projection-row-dot-read)
                           (fq468-projection-row-cell-window acl2::ssv-dot fq468-projection-commit-row))
           :do-not-induct t))
  :rule-classes nil)
