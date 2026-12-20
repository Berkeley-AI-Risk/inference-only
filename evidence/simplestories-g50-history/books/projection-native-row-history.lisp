(in-package "SV")

(include-book "projection-row-after-overwrite" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-product-to-accumulator" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-projection-rename-probes (names source)
  (if (endp names)
      nil
    (cons (cons (caar names) (cdr (hons-get (cdar names) source)))
          (fq468-projection-rename-probes (cdr names) source))))

; Both source maps come from the native tile. Use the accumulator map for
; the write gate, saved product, watched bank, and registered dot.
(defund fq468-projection-native-row-view (contacts bank)
  (append
   (fq468-projection-rename-probes
    '((kill . write-kill-seen) (begin . write-begin-seen) (read . read-seen)
      (read-row . row-seen) (product-valid . product-valid-seen)
      (product-row . product-row-seen) (product-first . product-first-seen)
      (saved-product . product-seen) (accumulator-bank . bank-seen) (dot . next-dot))
    bank)
   (fq468-projection-rename-probes
    '((reset-n . rst-low-seen) (accept . accept-seen) (first . first-seen)
      (last . last-seen) (activation . activation-seen) (weights . weights-seen)
      (busy . busy-seen) (slice . slice-seen) (beat-first . beat-first-seen)
      (beat-last . beat-last-seen) (op-valid . op-valid-seen) (op-row . op-row-seen)
      (op-first . op-first-seen) (op-last . op-last-seen) (product-last . product-last-seen)
      (tail . tail-seen) (saved-activation . saved-act-seen) (saved-weight . saved-w-seen))
    contacts)))

(defund fq468-projection-accumulator-controls-are-defined (row bank k outs)
  (and (unsigned-byte-p 1 (fq468-projection-tile-pin 'read-seen bank k outs))
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'write-kill-seen bank k outs))
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'write-begin-seen bank k outs))
       (unsigned-byte-p 1 (fq468-projection-tile-pin 'product-valid-seen bank k outs))
       (unsigned-byte-p 4 (fq468-projection-tile-pin 'product-row-seen bank k outs))
       (implies (fq468-projection-sampled-accumulator-write-p row bank k outs)
                (and (unsigned-byte-p 1 (fq468-projection-tile-pin 'product-first-seen bank k outs))
                     (unsigned-byte-p 26 (fq468-projection-tile-pin 'product-seen bank k outs))))))

(local (in-theory (disable fq468-outputs fq468-clock lhs-eval-zx nth nthcdr
                           fsm-eval g50-candidate-board-fsm)))

(local (defthm fq468-projection-native-view-selects-the-physical-row
  (equal (fq468-projection-row-cell row (fq468-projection-native-row-view contacts bank) k outs)
         (fq468-projection-sampled-accumulator-row row bank k outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-native-row-view fq468-projection-tile-pin
                                   fq468-projection-row-cell fq468-projection-sampled-accumulator-row)
                                  (4vec-part-select))))))

(local (defthm fq468-projection-native-view-selects-the-physical-write
  (let ((map (fq468-projection-native-row-view contacts bank)))
    (and (iff (fq468-projection-tile-write-enabled row map k outs)
              (fq468-projection-sampled-accumulator-write-p row bank k outs))
         (equal (ftl-pf (fq468-projection-tile-state map k outs))
                (fq468-projection-tile-pin 'product-first-seen bank k outs))
         (equal (ftl-pq (fq468-projection-tile-state map k outs))
                (logext 26 (fq468-projection-tile-pin 'product-seen bank k outs)))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-native-row-view fq468-projection-tile-pin
                                   fq468-projection-tile-write-enabled fq468-projection-tile-input
                                   fq468-projection-tile-state fq468-projection-sampled-accumulator-write-p
                                   ftl-acc-write-p ftl-mk-in ftl-mk-st ftl-field-functions)
                                  (logext loghead))))))

(defun fq468-projection-native-accumulator-window (n k row bank constraints envs outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-projection-native-accumulator-window (1- n) k row bank constraints envs outs)
           (fq468-clock constraints clock envs outs)
           (fq468-projection-accumulator-controls-are-defined row bank clock outs)))))

(local (defun fq468-projection-view-has-all-physical-probes (map)
  (if (endp map)
      t
    (and (consp (cadar map))
         (fq468-projection-view-has-all-physical-probes (cdr map))))))

(local (defthm fq468-projection-issue-ordinal-is-tile-and-row
  (implies (and (integerp ordinal) (equal (logtail 4 ordinal) tile)
                (equal (loghead 4 ordinal) row))
           (equal (+ (* 16 tile) row) ordinal))
  :hints (("Goal" :use ((:instance bitops::logapp-of-logtail (bitops::n 4) (bitops::x ordinal)))
           :in-theory (e/d (acl2::logapp) (bitops::logapp-of-logtail loghead logtail))))
  :rule-classes nil))

(local (in-theory (disable (:executable-counterpart fq468-projection-native-row-view))))

(defmacro fq468-prove-native-row-history (tile)
  (let* ((suffix (str::natstr tile))
         (bank-stem (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" suffix "-"))
         (contact-stem (concatenate 'string "FQ468-G50-PROJECTION-TILE-" suffix "-"))
         (bank (intern-in-package-of-symbol (concatenate 'string bank-stem "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string bank-stem "PORTS-FSM-CONSTRAINTS") 'fq468))
         (contacts (intern-in-package-of-symbol (concatenate 'string contact-stem "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (native-clock (intern-in-package-of-symbol (concatenate 'string bank-stem "UPDATES-THE-WATCHED-ACCUMULATOR") 'fq468))
         (native-read (intern-in-package-of-symbol (concatenate 'string bank-stem "REGISTERS-THE-ISSUED-DOT") 'fq468))
         (transition (intern-in-package-of-symbol (concatenate 'string contact-stem "NATIVE-ROW-CLOCK") 'fq468))
         (history (intern-in-package-of-symbol (concatenate 'string contact-stem "NATIVE-ROW-HISTORY-STARTS-AT-OVERWRITE") 'fq468))
         (registered (intern-in-package-of-symbol (concatenate 'string contact-stem "ISSUED-DOT-IS-THE-RANKED-MODEL-DOT") 'fq468))
         (view `(fq468-projection-native-row-view (,contacts) (,bank))))
    `(progn
       (assert-event (fq468-projection-view-has-all-physical-probes ,view))
       (local (defthm ,transition
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (unsigned-byte-p 4 row)
                         (fq468-clock (,constraints) k envs outs)
                         (fq468-projection-accumulator-controls-are-defined row (,bank) k outs)
                         (or (fq468-projection-row-overwrites row ,view k outs)
                             (integerp (fq468-projection-row-cell row ,view k outs))))
                    (fq468-projection-row-cell-clock row ,view k outs)))
         :hints (("Goal" :use (,native-clock)
                  :in-theory (e/d (fq468-projection-row-cell-clock fq468-projection-row-overwrites
                                   fq468-projection-accumulator-controls-are-defined)
                                  (loghead logext))
                  :do-not-induct t))
         :rule-classes nil))
       (defthm ,history
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (natp n) (natp k) (unsigned-byte-p 4 row)
                         (fq468-projection-native-accumulator-window n k row (,bank) (,constraints) envs outs))
                    (fq468-projection-row-overwrite-window n k row ,view outs)))
         :hints (("Goal" :induct (fq468-projection-native-accumulator-window
                                  n k row (,bank) (,constraints) envs (fq468-outputs envs initst)))
                 ("Subgoal *1/2"
                  :use ((:instance ,transition (k (+ k (* 2 (1- n)))))
                        (:instance fq468-projection-row-is-known-after-its-first-overwrite
                                   (n (1- n)) (map ,view) (outs (fq468-outputs envs initst))))))
         :rule-classes nil)
       (defthm ,registered
         (let* ((outs (fq468-outputs envs initst))
                (map ,view)
                (clock (+ k (* 2 n)))
                (issue (fq468-projection-tile-issue-edge-fsm-output-map))
                (ordinal (fq468-projection-tile-pin 'ordinal-seen issue clock outs))
                (source-prefix (nfix (- n (+ row 2)))))
           (implies (and (natp n) (natp k) (unsigned-byte-p 4 row)
                         (unsigned-byte-p 6 ordinal) (equal (logtail 4 ordinal) ,tile)
                         (equal (loghead 4 ordinal) row)
                         (equal (fq468-projection-tile-pin 'issue-seen issue clock outs) 1)
                         (fq468-clock (,constraints) clock envs outs)
                         (fq468-projection-native-accumulator-window n k row (,bank) (,constraints) envs outs)
                         (pe-empty (fq468-projection-tile-state map k outs))
                         (fq468-projection-tile-window n k map outs)
                         (fq468-projection-tile-parent-window n k ,tile map parent outs)
                         (fq468-projection-row-admission-window n k row map outs)
                         (fq468-projection-columns-have-rank 0 256 parent adapter engine k outs)
                         (fq468-projection-column-window n k parent adapter engine map outs)
                         (fq468-projection-parent-operand-window source-prefix k parent xs stripes outs)
                         (equal (fq468-projection-column-rank source-prefix k parent outs) 256)
                         (equal (len xs) 256) (equal (len stripes) 256)
                         (true-listp xs) (true-listp stripes)
                         (fq468-projection-a16-list-p xs))
                    (equal (logext 35 (fq468-projection-tile-pin
                                       'dot-seen (fq468-g50-projection-selected-postscale-view ,tile)
                                       (+ 2 clock) outs))
                           (acl2::ssv-dot xs stripes ordinal))))
         :hints (("Goal"
                  :use (,history (:instance ,native-read (k (+ k (* 2 n))))
                        (:instance fq468-projection-known-row-uses-the-complete-ranked-model-operands
                                   (tile-number ,tile) (tile ,view) (outs (fq468-outputs envs initst)))
                        (:instance fq468-projection-issue-ordinal-is-tile-and-row
                                   (tile ,tile)
                                   (ordinal (fq468-projection-tile-pin 'ordinal-seen
                                             (fq468-projection-tile-issue-edge-fsm-output-map)
                                             (+ k (* 2 n)) (fq468-outputs envs initst)))))
                  :in-theory (disable logext loghead logtail acl2::ssv-dot
                                      fq468-projection-native-accumulator-window
                                      fq468-projection-row-overwrite-window
                                      fq468-projection-tile-window fq468-projection-tile-parent-window
                                      fq468-projection-row-admission-window fq468-projection-column-window
                                      fq468-projection-parent-operand-window fq468-projection-a16-list-p)
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-row-history 0)
(fq468-prove-native-row-history 1)
(fq468-prove-native-row-history 2)
(fq468-prove-native-row-history 3)
