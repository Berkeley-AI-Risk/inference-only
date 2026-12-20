(in-package "SV")

(include-book "projection-native-row-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-head-ranked-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-column-cursor-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-native-column-transfer-clock (k envs outs)
  (let ((map (fq468-projection-column-cursor-ports-fsm-output-map)))
    (and (fq468-clock (fq468-projection-column-cursor-ports-fsm-constraints) k envs outs)
         (equal (fq468-projection-tile-pin 'ap-seen map k outs) 2)
         (equal (fq468-projection-tile-pin 'locked-seen map k outs) 1)
         (equal (fq468-projection-tile-pin 'clear-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'upstream-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'fail-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'af-seen map k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'valid-seen map k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'er-seen map k outs)))))

(defthm fq468-g50-projection-ranked-parent-view-uses-the-cursor-ports
  (let ((parent (fq468-g50-head-ranked-parent-view))
        (cursor (fq468-projection-column-cursor-ports-fsm-output-map)))
    (and (equal (cadr (hons-get 'phase parent)) (cadr (hons-get 'pp-seen cursor)))
         (equal (cadr (hons-get 'column parent)) (cadr (hons-get 'pc-seen cursor)))
         (equal (cadr (hons-get 'columns parent)) (cadr (hons-get 'pcs-seen cursor)))
         (equal (cadr (hons-get 'weight-take parent)) (cadr (hons-get 'take-seen cursor)))))
  :hints (("Goal" :in-theory (enable fq468-g50-head-ranked-parent-view
                                   fq468-head-group-activation-clock-fsm-output-map
                                   fq468-projection-column-cursor-ports-fsm-output-map
                                   fq468-projection-activation-ports-fsm-output-map)))
  :rule-classes nil)

(defun fq468-projection-native-column-transfer-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-column-transfer-window (1- n) k envs outs)
         (fq468-projection-native-column-transfer-clock (+ k (* 2 (1- n))) envs outs))))

(defun fq468-projection-tile-admission-count (n k tile outs)
  (if (zp n)
      0
    (+ (fq468-projection-tile-admission-count (1- n) k tile outs)
       (if (equal (ftl-accept (fq468-projection-tile-input tile (+ k (* 2 (1- n))) outs)) 1) 1 0))))

(defmacro fq468-prove-native-column-transfer (tile)
  (let* ((index (str::natstr tile))
         (prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" index "-"))
         (contact (intern-in-package-of-symbol (concatenate 'string prefix "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (bank (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" index "-PORTS-FSM-OUTPUT-MAP") 'fq468))
         (port (intern-in-package-of-symbol (concatenate 'string prefix "ACCEPT-PIN-IS-THE-ENGINE-TRANSFER") 'fq468))
         (accept (intern-in-package-of-symbol (concatenate 'string prefix "ACCEPTS-THE-PARENT-COLUMN-ON-THE-SAME-CLOCK") 'fq468))
         (count (intern-in-package-of-symbol (concatenate 'string prefix "ADMISSION-COUNT-FOLLOWS-THE-PARENT-RANK") 'fq468))
         (view `(fq468-projection-native-row-view (,contact) (,bank))))
    `(progn
       (local (defthm ,port
         (let ((contact (,contact))
               (cursor (fq468-projection-column-cursor-ports-fsm-output-map)))
           (equal (cadr (hons-get 'accept-seen contact))
                  (cadr (hons-get 'engine-take cursor))))
         :hints (("Goal" :in-theory (enable ,contact fq468-projection-column-cursor-ports-fsm-output-map)))
         :rule-classes nil))
       (defthm ,accept
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-column-transfer-clock k envs outs)
                    (equal (ftl-accept (fq468-projection-tile-input ,view k outs))
                           (fq468-projection-tile-pin 'weight-take (fq468-g50-head-ranked-parent-view) k outs))))
         :hints (("Goal"
                  :use (,port fq468-g50-projection-ranked-parent-view-uses-the-cursor-ports
                        (:instance fq468-g50-projection-clean-adapter-shares-the-parent-and-engine-weight-transfer
                                   (base-cycle k)))
                  :in-theory (e/d (fq468-projection-native-column-transfer-clock
                                   fq468-projection-tile-input fq468-projection-tile-pin fq468-projection-native-row-view
                                   fq468-clock fq468-outputs ftl-mk-in ftl-field-functions)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,count
         (let ((outs (fq468-outputs envs initst)))
           (implies (fq468-projection-native-column-transfer-window n k envs outs)
                    (equal (fq468-projection-tile-admission-count n k ,view outs)
                           (fq468-projection-column-rank n k (fq468-g50-head-ranked-parent-view) outs))))
         :hints (("Goal" :induct (fq468-projection-native-column-transfer-window n k envs (fq468-outputs envs initst))
                  :in-theory (e/d (fq468-projection-parent-takes-column)
                                  (fq468-outputs fq468-projection-tile-input ftl-accept)))
                 ("Subgoal *1/2" :use ((:instance ,accept (k (+ k (* 2 (1- n))))))))
         :rule-classes nil))))

(fq468-prove-native-column-transfer 0)
(fq468-prove-native-column-transfer 1)
(fq468-prove-native-column-transfer 2)
(fq468-prove-native-column-transfer 3)
