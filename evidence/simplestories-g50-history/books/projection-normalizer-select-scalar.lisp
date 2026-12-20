(in-package "SV")

(include-book "projection-normalizer-find-model-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; At the terminal zero frame, the physical candidate switches from the
; scan's lower bound to the output exponent zero.
(defund fq468-projection-select-scalar-prefix (slot rows model-state values exps)
  (let* ((candidate (fourth model-state))
         (have-value (equal (fifth model-state) 1))
         (done (equal slot rows))
         (scan-candidate (if (and done (not have-value)) -32 candidate)))
    (and (integerp candidate) (<= -32 candidate) (<= candidate 31)
         (equal (acl2::nrm-scan-candidate (nthcdr slot values) (nthcdr slot exps) scan-candidate)
                (acl2::nrm-scan-candidate values exps -32))
         (iff (or have-value (acl2::nrm-any-nonzero (nthcdr slot values)))
              (acl2::nrm-any-nonzero values))
         (implies (not have-value) (equal candidate (if done 0 -32)))
         (implies done (equal model-state (list (if have-value 4 7) rows 0 candidate
                                               (if have-value 1 0)))))))

(local (defthm fq468-projection-scalar-first-fit-bounds
  (let ((fit (acl2::nrm-first-fit (acl2::nrm-fit-length value) exponent (if (equal value 0) 1 0))))
    (implies (integerp exponent)
             (and (integerp fit) (<= -32 fit) (<= fit 31)
                  (implies (equal value 0) (equal fit -32)))))
  :hints (("Goal" :in-theory (e/d (acl2::nrm-first-fit acl2::nrm-fit-length)
                                 (integer-length abs))))
  :rule-classes nil))

(local (defthm fq468-projection-select-next-state-preserves-the-scalar-prefix
  (let* ((value (nth slot values)) (exponent (nth slot exps))
         (zero (if (equal value 0) 1 0))
         (next (fq468-projection-fit-sweep-next rows slot (fourth model-state) (fifth model-state)
                 (acl2::nrm-first-fit (acl2::nrm-fit-length value) exponent zero) zero)))
    (implies (and (natp slot) (< slot rows) (equal (len values) rows) (equal (len exps) rows)
                  (integerp exponent) (fq468-projection-select-scalar-prefix slot rows model-state values exps))
             (fq468-projection-select-scalar-prefix (+ 1 slot) rows next values exps)))
  :hints (("Goal"
           :use ((:instance fq468-projection-scalar-first-fit-bounds
                    (value (nth slot values)) (exponent (nth slot exps)))
                 (:instance acl2::nrm-scan-candidate-at-row
                    (acl2::i slot) (acl2::values values) (acl2::exps exps) (acl2::cand (fourth model-state)))
                 (:instance acl2::nrm-any-nonzero-at-row (acl2::i slot) (acl2::values values)))
           :in-theory (e/d (fq468-projection-select-scalar-prefix fq468-projection-fit-sweep-next max)
                           (acl2::nrm-scan-candidate acl2::nrm-any-nonzero acl2::nrm-first-fit
                            acl2::nrm-fit-length nth nthcdr))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-select-model-step-preserves-the-scalar-prefix
  (let* ((scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars)))
    (implies (and (natp slot) (posp rows) (< slot rows)
                  (fq468-projection-select-scalar-prefix
                   slot rows (fq468-projection-select-model-state slot rows records) values exps))
             (fq468-projection-select-scalar-prefix
              (+ 1 slot) rows (fq468-projection-select-model-state (+ 1 slot) rows records) values exps)))
  :hints (("Goal"
           :use ((:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                    (count rows) (slot 0))
                 (:instance fq468-projection-model-scalar-row-decodes-its-indexed-word
                    (count rows) (slot 0) (i slot))
                 (:instance fq468-projection-select-next-state-preserves-the-scalar-prefix
                    (model-state (fq468-projection-select-model-state slot rows records))
                    (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))))
           :expand ((fq468-projection-select-model-state (+ 1 slot) rows records))
           :in-theory (e/d (fq468-projection-record-fit-exponent acl2::nrm-record-exponent)
                           (fq468-projection-select-model-state fq468-projection-select-scalar-prefix
                            fq468-projection-model-scalar-rows fq468-projection-latest-input-word
                            fq468-projection-fit-sweep-next acl2::nrm-rows-p acl2::nrm-record-raw
                            acl2::nrm-first-fit acl2::nrm-fit-length strip-cars strip-cdrs
                            nth logext logtail))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-select-model-state-maintains-the-scalar-prefix
  (let ((scalars (fq468-projection-model-scalar-rows rows 0 records)))
    (implies (and (natp slots) (posp rows) (<= slots rows))
             (fq468-projection-select-scalar-prefix
              slots rows (fq468-projection-select-model-state slots rows records)
              (strip-cars scalars) (strip-cdrs scalars))))
  :hints (("Goal"
           :induct (fq468-projection-select-model-state slots rows records)
           :in-theory (e/d ((:induction fq468-projection-select-model-state))
                           ((:definition fq468-projection-select-model-state)
                            fq468-projection-model-scalar-rows strip-cars strip-cdrs))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((fq468-projection-select-model-state 0 rows records))
           :in-theory (e/d (fq468-projection-select-scalar-prefix nthcdr)
                           (acl2::nrm-scan-candidate acl2::nrm-any-nonzero)))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-select-model-step-preserves-the-scalar-prefix (slot (1- slots))))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-scalar-clamp-includes-the-scan-floor
  (equal (max -32 (acl2::nrm-clamp guess)) (acl2::nrm-clamp guess))
  :hints (("Goal" :in-theory (enable acl2::nrm-clamp max min)))))

(defthm fq468-projection-complete-select-model-supplies-the-scalar-entry-state
  (let* ((scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps)))
    (implies (posp rows)
             (equal (fq468-projection-select-model-state rows rows records)
                    (list (if guess 4 7) rows 0 (if guess (acl2::nrm-clamp guess) 0) (if guess 1 0)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-select-model-state-maintains-the-scalar-prefix (slots rows))
                 (:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                    (count rows) (slot 0))
                 (:instance acl2::nrm-scan-candidate-is-the-clamped-candidate
                    (acl2::cand -32)
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (acl2::exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance acl2::nrm-candidate-iff-any-nonzero
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (acl2::exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance acl2::nrm-scan-candidate-past-the-rows
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (acl2::exps (nthcdr rows (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                    (acl2::cand (fourth (fq468-projection-select-model-state rows rows records))))
                 (:instance acl2::nrm-any-nonzero-past-the-rows
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))))
           :in-theory (e/d (fq468-projection-select-scalar-prefix)
                           (fq468-projection-select-model-state fq468-projection-model-scalar-rows
                            acl2::nrm-scan-candidate acl2::nrm-any-nonzero acl2::ssv-candidate
                            acl2::nrm-rows-p acl2::nrm-scan-candidate-is-the-clamped-candidate
                            acl2::nrm-candidate-iff-any-nonzero acl2::nrm-scan-candidate-past-the-rows
                            acl2::nrm-any-nonzero-past-the-rows acl2::nrm-clamp max min strip-cars strip-cdrs nthcdr))
           :do-not-induct t))
  :rule-classes nil)
