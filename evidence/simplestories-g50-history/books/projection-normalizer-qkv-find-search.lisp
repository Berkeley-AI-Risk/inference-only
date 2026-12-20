(in-package "SV")

(include-book "projection-normalizer-qkv-find-pass" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-search" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-scalar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-oracle-exponent" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-find-pass-has-qualified-row-zero-clock
  (implies (and (posp rows) (natp k) (fq468-projection-find-pass-clocks rows k envs outs))
           (fq468-projection-find-row-clocks k envs outs))
  :hints (("Goal"
           :induct (fq468-projection-find-pass-clocks rows k envs outs)
           :in-theory (disable fq468-projection-find-row-clocks)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-projection-qualified-search-starts-with-a-qualified-find-row
  (implies (and (posp rows) (natp k)
                (fq468-projection-find-search-clocks rows candidate k records envs outs))
           (fq468-projection-find-row-clocks k envs outs))
  :hints (("Goal"
           :use fq468-projection-find-pass-has-qualified-row-zero-clock
           :expand ((fq468-projection-find-search-clocks rows candidate k records envs outs))
           :in-theory (disable fq468-projection-find-search-clocks fq468-projection-find-pass-clocks
                               fq468-projection-find-row-clocks fq468-projection-frame-fits)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-find-word-domain-is-monotone
  (implies (and (integerp initial) (integerp selected) (<= initial selected)
                (fq468-projection-find-words-in-shift-domain rows records initial))
           (fq468-projection-find-words-in-shift-domain rows records selected))
  :hints (("Goal"
           :induct (fq468-projection-find-words-in-shift-domain rows records initial)
           :in-theory (e/d (fq468-projection-find-words-in-shift-domain)
                           ((tau-system) fq468-projection-latest-input-word acl2::nrm-record-exponent
                            fq468-projection-record-fit-exponent))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defthm fq468-g50-projection-search-refines-the-frame-oracle-exponent
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (initial (acl2::nrm-clamp guess))
         (selected (acl2::ssv-select-exponent values exps))
         (after (fq468-projection-find-search-end rows initial k records)))
    (implies (and (natp k) (posp rows) (<= rows 682) guess
                  (integerp initial) (<= -32 initial) (<= initial 31)
                  (fq468-projection-find-words-in-shift-domain rows records initial)
                  (fq468-projection-find-pass-prefix 0 rows initial k records outs)
                  (fq468-projection-find-search-clocks rows initial k records envs outs))
             (and (equal (fq468-projection-find-state after outs)
                         (if (equal selected 32) (list 15 rows 0 31 0 1)
                           (list 7 rows 0 selected 1 0)))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs)
                  (integerp selected) (<= -32 selected) (<= selected 32)
                  (implies (< selected 32)
                           (and (acl2::ssv-fits values exps selected)
                                (fq468-projection-find-words-in-shift-domain rows records selected))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                    (count rows) (slot 0))
                 (:instance fq468-projection-oracle-exponent-matches-the-guarded-upward-search
                    (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance fq468-g50-projection-find-search-reaches-the-first-fit-or-exhausts-candidate-31
                    (candidate (acl2::nrm-clamp (acl2::ssv-candidate
                                (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                                (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))))
                 (:instance fq468-projection-find-word-domain-is-monotone
                    (initial (acl2::nrm-clamp (acl2::ssv-candidate
                              (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                              (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))))
                    (selected (acl2::ssv-select-exponent
                               (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                               (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))))
           :in-theory (disable fq468-outputs fq468-projection-find-pass-prefix fq468-projection-find-state
                               fq468-projection-find-search-clocks fq468-projection-find-search-end
                               fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                               fq468-projection-ram-holds-model-slots fq468-projection-find-words-in-shift-domain
                               fq468-projection-model-scalar-rows acl2::ssv-candidate acl2::ssv-select-exponent
                               acl2::ssv-exponent-up acl2::nrm-clamp acl2::ssv-fits acl2::nrm-rows-p
                               acl2::nrm-exponent-up-skips acl2::nrm-exponent-up-of-fitting
                               acl2::nrm-exponent-up-of-not-fitting strip-cars strip-cdrs)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-g50-projection-fixed-qkv-search-has-the-clamped-model-seed
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (scalars (fq468-projection-model-scalar-rows total 0 records))
         (values (strip-cars scalars))
         (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (initial (acl2::nrm-clamp guess)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  guess (fq468-projection-shifter-idle-p find outs)
                  (fq468-projection-find-search-clocks total initial find records envs outs))
             (and (integerp initial) (<= -32 initial) (<= initial 31)
                  (fq468-projection-find-words-in-shift-domain total records initial)
                  (fq468-projection-find-pass-prefix 0 total initial find records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-select-initializes-the-frame-fit-prefix
                 (:instance fq468-projection-complete-select-model-supplies-the-scalar-entry-state
                    (rows (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp)))
                 (:instance fq468-projection-select-candidate-bounds-the-first-fit-of-every-visited-record
                    (slots (if (equal job 0) 256 128)) (rows (if (equal job 0) 256 128)) (watched 0)
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp)))
                 (:instance fq468-qkv-model-frame-stays-in-shift-domain-at-or-above-select
                    (count (if (equal job 0) 256 128))
                    (candidate (fourth (fq468-projection-select-model-state
                                (if (equal job 0) 256 128) (if (equal job 0) 256 128)
                                (fq468-projection-frame-model-rows
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                 0 (if (equal job 0) 256 128) xs input-exp)))))
                 (:instance fq468-projection-qualified-search-starts-with-a-qualified-find-row
                    (rows (if (equal job 0) 256 128)) (outs (fq468-outputs envs initst))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128))))
                    (candidate (fourth (fq468-projection-select-model-state
                                (if (equal job 0) 256 128) (if (equal job 0) 256 128)
                                (fq468-projection-frame-model-rows
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                 0 (if (equal job 0) 256 128) xs input-exp))))))
           :in-theory (disable fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                               fq468-projection-frame-model-rows fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                               fq468-projection-select-model-state fq468-projection-select-clock-window
                               fq468-projection-find-pass-prefix fq468-projection-find-search-clocks
                               fq468-projection-find-row-clocks fq468-projection-shifter-idle-p
                               fq468-projection-find-words-in-shift-domain fq468-projection-model-scalar-rows
                               acl2::ssv-candidate acl2::nrm-clamp strip-cars strip-cdrs
                               qpw-wordsp fq468-projection-image-metadata-agrees)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-fixed-qkv-search-reaches-the-oracle-write-or-range-fault
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (scalars (fq468-projection-model-scalar-rows total 0 records))
         (values (strip-cars scalars))
         (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (initial (acl2::nrm-clamp guess))
         (selected (acl2::ssv-select-exponent values exps))
         (after (fq468-projection-find-search-end total initial find records)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  guess (fq468-projection-shifter-idle-p find outs)
                  (fq468-projection-find-search-clocks total initial find records envs outs))
             (and (equal (fq468-projection-find-state after outs)
                         (if (equal selected 32) (list 15 total 0 31 0 1)
                           (list 7 total 0 selected 1 0)))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots total after records outs)
                  (integerp selected) (<= -32 selected) (<= selected 32)
                  (implies (< selected 32)
                           (and (acl2::ssv-fits values exps selected)
                                (fq468-projection-find-words-in-shift-domain total records selected))))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-search-has-the-clamped-model-seed
                 (:instance fq468-g50-projection-search-refines-the-frame-oracle-exponent
                    (rows (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128))))))
           :in-theory (disable fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                               fq468-projection-frame-model-rows fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                               fq468-projection-select-model-state fq468-projection-select-clock-window
                               fq468-projection-find-pass-prefix fq468-projection-find-state
                               fq468-projection-find-search-clocks fq468-projection-find-search-end
                               fq468-projection-find-row-clocks fq468-projection-find-scan-registers-defined-p
                               fq468-projection-shifter-idle-p fq468-projection-ram-holds-model-slots
                               fq468-projection-find-words-in-shift-domain fq468-projection-model-scalar-rows
                               acl2::ssv-candidate acl2::ssv-select-exponent acl2::ssv-exponent-up acl2::nrm-clamp
                               acl2::ssv-fits acl2::nrm-rows-p strip-cars strip-cdrs
                               qpw-wordsp fq468-projection-image-metadata-agrees)
           :do-not-induct t))
  :rule-classes nil)
