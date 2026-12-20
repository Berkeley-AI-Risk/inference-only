(in-package "SV")

(include-book "projection-normalizer-find-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-model-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-invariant" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; At a FIND row boundary, the remaining suffix and the observed all-fit
; bit decide the fit of the same complete, still-owned scalar frame.
(defund fq468-projection-find-pass-prefix (slot rows candidate k records outs)
  (let* ((scalars (fq468-projection-model-scalar-rows rows 0 records))
         (all-fit (fq468-projection-find-pin 'all-fit-seen k outs)))
    (and (equal (fq468-projection-find-state k outs) (list 4 rows slot candidate all-fit 0))
         (fq468-projection-find-scan-registers-defined-p k outs)
         (fq468-projection-shifter-idle-p k outs)
         (fq468-projection-ram-holds-model-slots rows k records outs)
         (fq468-projection-find-prefix-agrees-with-fits
          slot candidate all-fit (strip-cars scalars) (strip-cdrs scalars)))))

(local (defthm fq468-projection-find-state-observes-its-fields
  (implies (equal (fq468-projection-find-state k outs) state)
           (and (equal (fq468-projection-find-pin 'phase-seen k outs) (first state))
                (equal (fq468-projection-find-pin 'rows-seen k outs) (second state))
                (equal (fq468-projection-find-pin 'scan-seen k outs) (third state))
                (equal (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)) (fourth state))
                (equal (fq468-projection-find-pin 'all-fit-seen k outs) (fifth state))
                (equal (fq468-projection-find-pin 'fault-seen k outs) (sixth state))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-find-state)
                                 (fq468-projection-find-pin logext))))
  :rule-classes nil))

(defthm fq468-projection-find-pass-entry-initializes-the-fit-prefix
  (implies (and (equal (fq468-projection-find-state k outs) (list 4 rows 0 candidate 1 0))
                (fq468-projection-find-scan-registers-defined-p k outs)
                (fq468-projection-shifter-idle-p k outs)
                (fq468-projection-ram-holds-model-slots rows k records outs))
           (fq468-projection-find-pass-prefix 0 rows candidate k records outs))
  :hints (("Goal"
           :use ((:instance fq468-projection-find-state-observes-its-fields
                    (state (list 4 rows 0 candidate 1 0))))
           :in-theory (e/d (fq468-projection-find-pass-prefix
                            fq468-projection-find-prefix-agrees-with-fits nthcdr)
                           (fq468-projection-find-state fq468-projection-find-pin
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-model-scalar-rows fq468-projection-ram-holds-model-slots
                            acl2::ssv-fits strip-cars strip-cdrs))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-find-prefix-identifies-its-row-operands
  (implies (fq468-projection-find-pass-prefix slot rows candidate k records outs)
           (and (equal (fq468-projection-find-pin 'phase-seen k outs) 4)
                (equal (fq468-projection-find-pin 'rows-seen k outs) rows)
                (equal (fq468-projection-find-pin 'scan-seen k outs) slot)
                (equal (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)) candidate)
                (unsigned-byte-p 1 (fq468-projection-find-pin 'all-fit-seen k outs))))
  :hints (("Goal"
           :use ((:instance fq468-projection-find-state-observes-its-fields
                    (state (list 4 rows slot candidate
                                 (fq468-projection-find-pin 'all-fit-seen k outs) 0))))
           :in-theory (e/d (fq468-projection-find-pass-prefix
                            fq468-projection-find-scan-registers-defined-p)
                           (fq468-projection-find-state fq468-projection-find-pin logext unsigned-byte-p
                            fq468-projection-model-scalar-rows fq468-projection-ram-holds-model-slots
                            fq468-projection-find-prefix-agrees-with-fits))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-find-slot-uses-the-same-model-scalars
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (value (nth slot (strip-cars scalars)))
         (exponent (nth slot (strip-cdrs scalars)))
         (all-fit (fq468-projection-find-pin 'all-fit-seen k outs))
         (rounded (acl2::ssv-rne-shift value (- candidate exponent))))
    (implies (and (natp k) (natp slot) (posp rows) (< slot rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (fq468-projection-find-pass-prefix slot rows candidate k records outs)
                  (fq468-projection-find-row-clocks k envs outs))
             (and (equal (fq468-projection-find-state (+ 12 k) outs)
                         (fq468-projection-find-evaluate-row rows slot candidate all-fit rounded))
                  (fq468-projection-find-scan-registers-defined-p (+ 12 k) outs)
                  (fq468-projection-shifter-idle-p (+ 12 k) outs)
                  (fq468-projection-ram-holds-model-slots rows (+ 12 k) records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-find-row-checks-the-exact-rounded-scalar
                 (:instance fq468-g50-projection-find-pass-keeps-the-entire-model-frame (slots 1) (count rows))
                 (:instance fq468-projection-find-domain-covers-each-model-slot (count rows))
                 (:instance fq468-projection-find-prefix-identifies-its-row-operands
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-find-model-ram-supplies-its-indexed-word
                    (count rows) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-model-scalar-row-decodes-its-indexed-word
                    (count rows) (slot 0) (i slot)))
           :in-theory (e/d (fq468-projection-find-pass-prefix fq468-projection-find-pass-clocks)
                           (fq468-outputs fq468-projection-find-row-clocks
                            fq468-projection-find-state fq468-projection-find-pin
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-model-scalar-rows fq468-projection-ram-holds-model-slots
                            fq468-projection-find-prefix-agrees-with-fits
                            fq468-projection-find-evaluate-row fq468-projection-record-slot
                            fq468-projection-find-words-in-shift-domain fq468-projection-record-fit-exponent
                            fq468-projection-latest-input-word acl2::nrm-record-raw acl2::nrm-record-exponent
                            acl2::ssv-rne-shift strip-cars strip-cdrs nth unsigned-byte-p logext))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-find-scalar-exponent-is-an-integer
  (let ((rows (fq468-projection-model-scalar-rows count 0 records)))
    (implies (and (natp slot) (natp count) (< slot count))
             (integerp (nth slot (strip-cdrs rows)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-model-scalar-row-decodes-its-indexed-word
                    (slot 0) (i slot)))
           :in-theory (e/d (acl2::nrm-record-exponent)
                           (fq468-projection-model-scalar-rows fq468-projection-latest-input-word
                            strip-cdrs nth logtail logext))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-find-pass-advances-its-fit-prefix
  (let ((outs (fq468-outputs envs initst)) (after (+ 12 k)))
    (implies (and (natp k) (natp slot) (posp rows) (< (+ 1 slot) rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (fq468-projection-find-pass-prefix slot rows candidate k records outs)
                  (fq468-projection-find-row-clocks k envs outs))
             (fq468-projection-find-pass-prefix (+ 1 slot) rows candidate after records outs)))
  :hints (("Goal"
           :use (fq468-projection-find-slot-uses-the-same-model-scalars
                 (:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                   (count rows) (slot 0))
                 (:instance fq468-projection-find-scalar-exponent-is-an-integer (count rows))
                 (:instance fq468-projection-find-prefix-agrees-with-fits-after-a-nonterminal-row
                   (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                   (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))
                   (all-fit (fq468-projection-find-pin 'all-fit-seen k (fq468-outputs envs initst))))
                 (:instance fq468-projection-find-state-observes-its-fields
                   (k (+ 12 k)) (outs (fq468-outputs envs initst))
                   (state (fq468-projection-find-evaluate-row
                           rows slot candidate (fq468-projection-find-pin 'all-fit-seen k (fq468-outputs envs initst))
                           (acl2::ssv-rne-shift
                            (nth slot (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                            (- candidate (nth slot (strip-cdrs
                                                    (fq468-projection-model-scalar-rows rows 0 records)))))))))
           :in-theory (e/d (fq468-projection-find-pass-prefix fq468-projection-find-evaluate-row)
                           (fq468-outputs fq468-projection-find-row-clocks
                            fq468-projection-find-state fq468-projection-find-pin
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-model-scalar-rows fq468-projection-ram-holds-model-slots
                            fq468-projection-find-prefix-agrees-with-fits
                            fq468-projection-find-words-in-shift-domain acl2::nrm-rows-p
                            acl2::ssv-i16-p acl2::ssv-rne-shift strip-cars strip-cdrs nth logext))
           :do-not-induct t))
  :rule-classes nil))

(local
 (defun fq468-projection-find-pass-countdown (slots)
   (if (zp slots)
       nil
     (cons slots (fq468-projection-find-pass-countdown (1- slots))))))

(defthm fq468-g50-projection-find-pass-maintains-the-scalar-fit-prefix
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp slots) (posp rows) (< slots rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (fq468-projection-find-pass-prefix 0 rows candidate k records outs)
                  (fq468-projection-find-pass-clocks slots k envs outs))
             (fq468-projection-find-pass-prefix slots rows candidate (+ k (* 12 slots)) records outs)))
  :hints (("Goal"
           :induct (fq468-projection-find-pass-countdown slots)
           :in-theory (e/d (fq468-projection-find-pass-clocks)
                           ((tau-system) fq468-outputs fq468-projection-find-pass-prefix
                            fq468-projection-find-words-in-shift-domain fq468-projection-find-row-clocks))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-find-pass-advances-its-fit-prefix
                    (k (+ k (* 12 (1- slots)))) (slot (1- slots))))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-complete-find-clocks-give-prefix-and-final-row
  (implies (and (posp rows) (fq468-projection-find-pass-clocks rows k envs outs))
           (and (fq468-projection-find-pass-clocks (1- rows) k envs outs)
                (fq468-projection-find-row-clocks (+ k (* 12 (1- rows))) envs outs)))
  :hints (("Goal"
           :expand ((fq468-projection-find-pass-clocks rows k envs outs))
           :in-theory (disable fq468-projection-find-pass-clocks fq468-projection-find-row-clocks)))))

(local (defthm fq468-projection-find-prefix-provides-a-scalar-fit-bit
  (implies (fq468-projection-find-pass-prefix slot rows candidate k records outs)
           (unsigned-byte-p 1 (fq468-projection-find-pin 'all-fit-seen k outs)))
  :hints (("Goal"
           :use fq468-projection-find-prefix-identifies-its-row-operands
           :in-theory (disable fq468-projection-find-pass-prefix fq468-projection-find-pin
                               unsigned-byte-p)))
  :rule-classes nil))

(defthm fq468-g50-projection-complete-find-pass-decides-the-exact-frame-fit
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (fits (acl2::ssv-fits (strip-cars scalars) (strip-cdrs scalars) candidate))
         (after (+ k (* 12 rows))))
    (implies (and (natp k) (posp rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (fq468-projection-find-pass-prefix 0 rows candidate k records outs)
                  (fq468-projection-find-pass-clocks rows k envs outs))
             (and (equal (fq468-projection-find-state after outs)
                         (cond (fits (list 7 rows 0 candidate 1 0))
                               ((equal candidate 31) (list 15 rows 0 31 0 1))
                               (t (list 4 rows 0 (+ 1 candidate) 1 0))))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-find-pass-maintains-the-scalar-fit-prefix (slots (1- rows)))
                 (:instance fq468-projection-complete-find-clocks-give-prefix-and-final-row
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-find-slot-uses-the-same-model-scalars
                    (k (+ k (* 12 (1- rows)))) (slot (1- rows)))
                 (:instance fq468-projection-find-prefix-provides-a-scalar-fit-bit
                    (k (+ k (* 12 (1- rows)))) (slot (1- rows)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                    (count rows) (slot 0))
                 (:instance fq468-projection-find-scalar-exponent-is-an-integer
                    (count rows) (slot (1- rows)))
                 (:instance fq468-projection-final-find-row-decides-whether-the-scalar-candidate-fits
                    (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))
                    (all-fit (fq468-projection-find-pin 'all-fit-seen (+ k (* 12 (1- rows)))
                                                       (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-find-pass-prefix)
                           (fq468-outputs fq468-projection-find-pass-clocks fq468-projection-find-row-clocks
                            fq468-projection-find-state fq468-projection-find-pin
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-model-scalar-rows fq468-projection-ram-holds-model-slots
                            fq468-projection-find-prefix-agrees-with-fits fq468-projection-find-evaluate-row
                            fq468-projection-find-words-in-shift-domain acl2::nrm-rows-p
                            acl2::ssv-fits acl2::ssv-rne-shift strip-cars strip-cdrs nth logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
