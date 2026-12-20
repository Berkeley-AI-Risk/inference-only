(in-package "SV")

(include-book "projection-normalizer-find-pass" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-frame-fits (rows records candidate)
  (let ((scalars (fq468-projection-model-scalar-rows rows 0 records)))
    (acl2::ssv-fits (strip-cars scalars) (strip-cdrs scalars) candidate)))

(defun fq468-projection-find-search-clocks (rows candidate k records envs outs)
  (declare (xargs :measure (nfix (- 32 (ifix candidate)))))
  (and (fq468-projection-find-pass-clocks rows k envs outs)
       (or (not (and (integerp candidate) (< candidate 31)))
           (fq468-projection-frame-fits rows records candidate)
           (fq468-projection-find-search-clocks
            rows (+ 1 candidate) (+ k (* 12 rows)) records envs outs))))

(defun fq468-projection-find-search-end (rows candidate k records)
  (declare (xargs :measure (nfix (- 32 (ifix candidate)))))
  (let ((after (+ k (* 12 rows))))
    (if (and (integerp candidate) (< candidate 31)
             (not (fq468-projection-frame-fits rows records candidate)))
        (fq468-projection-find-search-end rows (+ 1 candidate) after records)
      after)))

(local (defthm fq468-projection-find-shift-domain-survives-a-retry
  (implies (and (integerp candidate)
                (fq468-projection-find-words-in-shift-domain rows records candidate))
           (fq468-projection-find-words-in-shift-domain rows records (+ 1 candidate)))
  :hints (("Goal"
           :induct (fq468-projection-find-words-in-shift-domain rows records candidate)
           :in-theory (e/d (fq468-projection-find-words-in-shift-domain)
                           ((tau-system) fq468-projection-latest-input-word acl2::nrm-record-exponent
                            fq468-projection-record-fit-exponent))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-projection-find-exponent-up-at-candidate-31
  (implies (not (acl2::ssv-fits values exps 31))
           (equal (acl2::ssv-exponent-up values exps 31) 32))
  :hints (("Goal"
           :use ((:instance acl2::nrm-exponent-up-of-not-fitting
                    (acl2::c 31) (acl2::values values) (acl2::exps exps)))
           :expand ((acl2::ssv-exponent-up values exps 32))
           :in-theory (disable acl2::ssv-exponent-up acl2::ssv-fits
                               acl2::nrm-exponent-up-of-not-fitting)))
  :rule-classes nil))

(local (defthm fq468-projection-find-retry-provides-the-next-pass-prefix
  (let* ((outs (fq468-outputs envs initst)) (after (+ k (* 12 rows))))
    (implies (and (natp k) (posp rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (< candidate 31)
                  (not (fq468-projection-frame-fits rows records candidate))
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (fq468-projection-find-pass-prefix 0 rows candidate k records outs)
                  (fq468-projection-find-pass-clocks rows k envs outs))
             (and (fq468-projection-find-pass-prefix 0 rows (+ 1 candidate) after records outs)
                  (fq468-projection-find-words-in-shift-domain rows records (+ 1 candidate)))))
  :hints (("Goal"
           :use (fq468-g50-projection-complete-find-pass-decides-the-exact-frame-fit
                 fq468-projection-find-shift-domain-survives-a-retry
                 (:instance fq468-projection-find-pass-entry-initializes-the-fit-prefix
                    (k (+ k (* 12 rows))) (candidate (+ 1 candidate)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-frame-fits)
                           (fq468-outputs fq468-projection-find-pass-prefix fq468-projection-find-pass-clocks
                            fq468-projection-find-words-in-shift-domain fq468-projection-find-state
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-ram-holds-model-slots fq468-projection-model-scalar-rows
                            acl2::ssv-fits strip-cars strip-cdrs))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-find-search-reaches-the-first-fit-or-exhausts-candidate-31
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars))
         (exps (strip-cdrs scalars))
         (selected (acl2::ssv-exponent-up values exps candidate))
         (after (fq468-projection-find-search-end rows candidate k records)))
    (implies (and (natp k) (posp rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (fq468-projection-find-pass-prefix 0 rows candidate k records outs)
                  (fq468-projection-find-search-clocks rows candidate k records envs outs))
             (and (equal (fq468-projection-find-state after outs)
                         (if (equal selected 32)
                             (list 15 rows 0 31 0 1)
                           (list 7 rows 0 selected 1 0)))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :induct (fq468-projection-find-search-end rows candidate k records)
           :in-theory (e/d (fq468-projection-frame-fits)
                           (fq468-outputs fq468-projection-find-pass-clocks fq468-projection-find-pass-prefix
                            fq468-projection-find-words-in-shift-domain fq468-projection-find-state
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-ram-holds-model-slots fq468-projection-model-scalar-rows
                            acl2::ssv-fits acl2::ssv-exponent-up acl2::nrm-exponent-up-of-not-fitting
                            acl2::nrm-exponent-up-of-fitting strip-cars strip-cdrs))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-projection-complete-find-pass-decides-the-exact-frame-fit
                 (:instance acl2::nrm-exponent-up-of-fitting
                    (acl2::c candidate)
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (acl2::exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance fq468-projection-find-exponent-up-at-candidate-31
                    (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use (fq468-projection-find-retry-provides-the-next-pass-prefix
                 (:instance acl2::nrm-exponent-up-of-not-fitting
                    (acl2::c candidate)
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (acl2::exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))))
           :do-not-induct t))
  :rule-classes nil)
