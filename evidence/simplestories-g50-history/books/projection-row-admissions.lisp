(in-package "SV")

(include-book "projection-row-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-row-delayed-admission (age k row tile-map parent-map outs)
  (let* ((accepted (- age (+ row 2)))
         (clock (+ k (* 2 accepted)))
         (source (fq468-projection-tile-input tile-map clock outs)))
    (and (natp accepted) (equal (ftl-accept source) 1)
         (list (logext 16 (fq468-projection-tile-pin 'saved-word-seen parent-map clock outs))
               (fq468-projection-tile-pin 'weight-word-seen parent-map clock outs)
               (equal (ftl-first source) 1)))))

(defund fq468-projection-row-admission-survives (age k row tile-map outs)
  (let* ((accepted (- age (+ row 2)))
         (source (fq468-projection-tile-input tile-map (+ k (* 2 accepted)) outs))
         (capture (fq468-projection-tile-input tile-map (+ k (* 2 (1- age))) outs))
         (write (fq468-projection-tile-input tile-map (+ k (* 2 age)) outs)))
    (implies (and (natp accepted) (equal (ftl-accept source) 1))
             (and (not (ftl-clr (ftl-kill source) (ftl-begin source)))
                  (fq468-projection-tile-continues-the-beat row accepted k tile-map outs)
                  (not (ftl-clr (ftl-kill capture) (ftl-begin capture)))
                  (equal (ftl-kill write) 0) (equal (ftl-begin write) 0) (equal (ftl-read write) 0)))))

(local (in-theory
        (disable fq468-projection-tile-window fq468-projection-tile-history
                 fq468-projection-tile-input fq468-projection-tile-state
                 fq468-projection-tile-continues-the-beat
                 ftl-field-functions ftl-accept ftl-kill ftl-begin ftl-read ftl-first
                 pe-tag loghead logext logtail)))

(defthm fq468-projection-row-write-and-delayed-admission-record-agree
  (implies (and (natp n) (natp k) (natp row) (< row 16)
                (pe-empty (fq468-projection-tile-state tile-map k outs))
                (fq468-projection-tile-window n k tile-map outs)
                (fq468-projection-row-admission-survives n k row tile-map outs))
           (equal (fq468-projection-row-effect n k row tile-map parent-map outs)
                  (fq468-projection-row-delayed-admission n k row tile-map parent-map outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-enabled-write-uses-its-original-signed-operands
                            (map tile-map))
                 (:instance fq468-projection-tile-surviving-admission-writes-at-the-row-clock
                            (map tile-map) (age (- n (+ row 2)))))
           :in-theory (e/d (fq468-projection-row-effect fq468-projection-row-delayed-admission
                            fq468-projection-row-admission-survives)
                           (ftl-mul ftl-weight-row))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-row-admission-window (n k row tile-map outs)
  (if (zp n)
      t
    (and (fq468-projection-row-admission-window (1- n) k row tile-map outs)
         (fq468-projection-row-admission-survives (1- n) k row tile-map outs))))

(defun fq468-projection-row-admitted-effects (n k row tile-map parent-map outs)
  (if (zp n)
      nil
    (let* ((prior (fq468-projection-row-admitted-effects (1- n) k row tile-map parent-map outs))
           (record (fq468-projection-row-delayed-admission (1- n) k row tile-map parent-map outs)))
      (if record (cons record prior) prior))))

(defthm fq468-projection-row-writes-are-the-delayed-admission-history
  (implies (and (natp n) (natp k) (natp row) (< row 16)
                (pe-empty (fq468-projection-tile-state tile-map k outs))
                (fq468-projection-tile-window n k tile-map outs)
                (fq468-projection-row-admission-window n k row tile-map outs))
           (equal (fq468-projection-row-effects n k row tile-map parent-map outs)
                  (fq468-projection-row-admitted-effects n k row tile-map parent-map outs)))
  :hints (("Goal" :induct (fq468-projection-row-effects n k row tile-map parent-map outs)
           :in-theory (enable fq468-projection-tile-window))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-row-write-and-delayed-admission-record-agree (n (1- n)))))
          ("Subgoal *1/3"
           :use ((:instance fq468-projection-row-write-and-delayed-admission-record-agree (n (1- n)))))))

(defthm fq468-projection-row-registered-dot-follows-the-admitted-columns
  (let ((clock (+ k (* 2 n)))
        (global-row (+ (* 16 tile) row)))
    (implies (and (natp k) (natp n) (natp tile) (< tile 4) (natp row) (< row 16)
                  (pe-empty (fq468-projection-tile-state tile-map k outs))
                  (fq468-projection-tile-window n k tile-map outs)
                  (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
                  (fq468-projection-row-cell-window n k row tile-map outs)
                  (fq468-projection-row-dot-read row tile-map clock outs)
                  (fq468-projection-row-admission-window n k row tile-map outs)
                  (equal (fq468-projection-row-admitted-effects n k row tile-map parent-map outs)
                         (fq468-projection-column-effects xs stripes t))
                  (equal (len xs) 256)
                  (equal (len stripes) 256)
                  (fq468-projection-a16-list-p xs))
             (equal (logext 35 (fq468-projection-tile-pin 'dot tile-map (+ 2 clock) outs))
                    (acl2::ssv-dot xs stripes global-row))))
  :hints (("Goal"
           :use (fq468-projection-row-registered-dot-matches-the-complete-model-fold)
           :in-theory (disable fq468-projection-row-admission-window fq468-projection-row-admitted-effects
                               fq468-projection-row-effects acl2::ssv-dot)
           :do-not-induct t))
  :rule-classes nil)
