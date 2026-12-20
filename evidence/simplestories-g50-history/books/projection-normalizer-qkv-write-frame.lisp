(in-package "SV")

(include-book "projection-normalizer-qkv-find-search" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-qkv-zero-write" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-write-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-oracle-write-start (rows select-end records)
  (let* ((scalars (fq468-projection-model-scalar-rows rows 0 records))
         (guess (acl2::ssv-candidate (strip-cars scalars) (strip-cdrs scalars))))
    (if guess (fq468-projection-find-search-end rows (acl2::nrm-clamp guess) select-end records)
      select-end)))

(defund fq468-projection-oracle-write-seed (rows k records outs)
  (let* ((scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (candidate (acl2::ssv-select-exponent values exps)))
    (and (natp k) (integerp candidate) (<= -32 candidate) (<= candidate 31)
         (equal (fq468-projection-find-state k outs) (list 7 rows 0 candidate 1 0))
         (fq468-projection-find-scan-registers-defined-p k outs)
         (fq468-projection-shifter-idle-p k outs)
         (fq468-projection-ram-holds-model-slots rows k records outs)
         (fq468-projection-find-words-in-shift-domain rows records candidate)
         (acl2::ssv-fits values exps candidate))))

(local (defthm fq468-projection-search-end-is-a-natural-clock-index
  (implies (and (natp rows) (natp k))
           (natp (fq468-projection-find-search-end rows candidate k records)))
  :hints (("Goal"
           :induct (fq468-projection-find-search-end rows candidate k records)
           :in-theory (disable fq468-projection-frame-fits)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defthm fq468-g50-normalizer-modeled-select-exit-reaches-oracle-write-or-fault
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (initial (if guess (acl2::nrm-clamp guess) 0))
         (selected (acl2::ssv-select-exponent values exps))
         (after (fq468-projection-oracle-write-start rows k records)))
    (implies (and (natp k) (posp rows) (<= rows 682)
                  (integerp initial) (<= -32 initial) (<= initial 31)
                  (fq468-projection-find-words-in-shift-domain rows records initial)
                  (if guess
                      (and (fq468-projection-find-pass-prefix 0 rows initial k records outs)
                           (fq468-projection-find-search-clocks rows initial k records envs outs))
                    (and (equal (fq468-projection-find-state k outs) (list 7 rows 0 0 1 0))
                         (fq468-projection-find-scan-registers-defined-p k outs)
                         (fq468-projection-shifter-idle-p k outs)
                         (fq468-projection-ram-holds-model-slots rows k records outs))))
             (if (equal selected 32)
                 (and (equal (fq468-projection-find-state after outs) (list 15 rows 0 31 0 1))
                      (fq468-projection-find-scan-registers-defined-p after outs)
                      (fq468-projection-shifter-idle-p after outs)
                      (fq468-projection-ram-holds-model-slots rows after records outs))
               (fq468-projection-oracle-write-seed rows after records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-search-refines-the-frame-oracle-exponent
                 (:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                   (count rows) (slot 0))
                 (:instance fq468-projection-oracle-exponent-matches-the-guarded-upward-search
                   (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                   (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance fq468-projection-search-end-is-a-natural-clock-index
                   (candidate (acl2::nrm-clamp (acl2::ssv-candidate
                               (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                               (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)))))))
           :in-theory (e/d (fq468-projection-oracle-write-start fq468-projection-oracle-write-seed)
                           (fq468-outputs fq468-projection-find-pass-prefix fq468-projection-find-search-end
                            fq468-projection-find-search-clocks fq468-projection-find-state
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-ram-holds-model-slots fq468-projection-find-words-in-shift-domain
                            fq468-projection-model-scalar-rows acl2::ssv-candidate acl2::nrm-clamp
                            acl2::ssv-select-exponent acl2::ssv-fits acl2::nrm-rows-p
                            acl2::ssv-exponent-up strip-cars strip-cdrs))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-nonempty-write-frame-qualifies-the-initial-row
  (implies (and (consp stalls) (fq468-projection-write-frame-clocks stalls k envs outs))
           (fq468-projection-find-row-clocks k envs outs))
  :hints (("Goal"
           :expand ((fq468-projection-write-frame-clocks stalls k envs outs))
           :in-theory (e/d (fq468-projection-write-row-clocks)
                           (fq468-projection-write-frame-clocks fq468-projection-find-row-clocks
                            fq468-projection-write-stall-window fq468-projection-write-result-clock))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-fixed-qkv-selection-supplies-the-oracle-write-seed
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (rows (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 rows xs input-exp))
         (select (+ k (* 2 n)))
         (select-end (+ select (* 8 rows)))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (write (fq468-projection-oracle-write-start rows select-end records)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 rows xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) rows envs outs)
                  (fq468-projection-select-clock-window rows select envs outs)
                  (fq468-projection-shifter-idle-p select-end outs)
                  (if guess (fq468-projection-find-search-clocks rows (acl2::nrm-clamp guess) select-end records envs outs)
                    (fq468-projection-find-row-clocks select-end envs outs))
                  (< (acl2::ssv-select-exponent values exps) 32))
             (fq468-projection-oracle-write-seed rows write records outs)))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-search-reaches-the-oracle-write-or-range-fault
                 fq468-g50-projection-fixed-qkv-zero-frame-starts-write-at-exponent-zero
                 (:instance fq468-projection-search-end-is-a-natural-clock-index
                    (rows (if (equal job 0) 256 128))
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                   (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128))))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))
                    (candidate (acl2::nrm-clamp (acl2::ssv-candidate
                                 (strip-cars (fq468-projection-model-scalar-rows
                                  (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                  0 (if (equal job 0) 256 128) xs input-exp)))
                                 (strip-cdrs (fq468-projection-model-scalar-rows
                                  (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                  0 (if (equal job 0) 256 128) xs input-exp))))))))
           :in-theory (e/d (fq468-projection-oracle-write-start fq468-projection-oracle-write-seed)
                           (fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                            fq468-projection-frame-model-rows fq468-projection-native-frame-window
                            fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                            fq468-projection-select-clock-window fq468-projection-find-search-clocks
                            fq468-projection-find-search-end fq468-projection-find-row-clocks
                            fq468-projection-find-state fq468-projection-find-scan-registers-defined-p
                            fq468-projection-shifter-idle-p fq468-projection-ram-holds-model-slots
                            fq468-projection-find-words-in-shift-domain fq468-projection-model-scalar-rows
                            acl2::ssv-candidate acl2::ssv-select-exponent acl2::nrm-clamp acl2::ssv-fits
                            strip-cars strip-cdrs qpw-wordsp fq468-projection-image-metadata-agrees))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-oracle-write-seed-retires-the-complete-frame
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (normalized (acl2::ssv-normalize-mixed (strip-cars scalars) (strip-cdrs scalars)))
         (after (fq468-projection-write-frame-end stalls k)))
    (implies (and (posp rows) (<= rows 682) (equal (len stalls) rows)
                  (fq468-projection-oracle-write-seed rows k records outs)
                  (fq468-projection-write-frame-clocks stalls k envs outs))
             (and (fq468-projection-modeled-write-frame-transfers stalls 0 k rows (car normalized) (cdr normalized) outs)
                  (equal (fq468-projection-find-state after outs) (list 10 rows (1- rows) (car normalized) 1 0))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-modeled-write-frame-retires-its-ordered-mantissas
                    (slot 0) (all-fit 1)
                    (candidate (acl2::ssv-select-exponent
                                 (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                                 (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))))
           :in-theory (e/d (fq468-projection-oracle-write-seed acl2::ssv-normalize-mixed)
                           (fq468-outputs fq468-projection-write-frame-clocks fq468-projection-write-frame-end
                            fq468-projection-modeled-write-frame-transfers fq468-projection-find-state
                            fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                            fq468-projection-ram-holds-model-slots fq468-projection-find-words-in-shift-domain
                            fq468-projection-model-scalar-rows acl2::ssv-select-exponent acl2::ssv-fits
                            acl2::ssv-mantissas strip-cars strip-cdrs))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-fixed-qkv-retires-its-complete-oracle-normalization
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (rows (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 rows xs input-exp))
         (select (+ k (* 2 n)))
         (select-end (+ select (* 8 rows)))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (guess (acl2::ssv-candidate values exps))
         (normalized (acl2::ssv-normalize-mixed values exps))
         (write (fq468-projection-oracle-write-start rows select-end records))
         (after (fq468-projection-write-frame-end stalls write)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 rows xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) rows envs outs)
                  (fq468-projection-select-clock-window rows select envs outs)
                  (fq468-projection-shifter-idle-p select-end outs)
                  (implies guess (fq468-projection-find-search-clocks
                                   rows (acl2::nrm-clamp guess) select-end records envs outs))
                  (< (acl2::ssv-select-exponent values exps) 32)
                  (equal (len stalls) rows)
                  (fq468-projection-write-frame-clocks stalls write envs outs))
             (and (fq468-projection-modeled-write-frame-transfers stalls 0 write rows (car normalized) (cdr normalized) outs)
                  (equal (fq468-projection-find-state after outs) (list 10 rows (1- rows) (car normalized) 1 0))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-selection-supplies-the-oracle-write-seed
                 (:instance fq468-g50-projection-oracle-write-seed-retires-the-complete-frame
                   (rows (if (equal job 0) 256 128))
                   (records (fq468-projection-frame-model-rows
                             (fq468-qkv-native-frame-groups schedule layer job 0 image)
                             0 (if (equal job 0) 256 128) xs input-exp))
                   (k (fq468-projection-oracle-write-start
                       (if (equal job 0) 256 128)
                       (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128)))
                       (fq468-projection-frame-model-rows
                        (fq468-qkv-native-frame-groups schedule layer job 0 image)
                        0 (if (equal job 0) 256 128) xs input-exp))))
                 (:instance fq468-projection-nonempty-write-frame-qualifies-the-initial-row
                   (outs (fq468-outputs envs initst))
                   (k (fq468-projection-oracle-write-start
                       (if (equal job 0) 256 128)
                       (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128)))
                       (fq468-projection-frame-model-rows
                        (fq468-qkv-native-frame-groups schedule layer job 0 image)
                        0 (if (equal job 0) 256 128) xs input-exp)))))
           :in-theory (e/d (fq468-projection-oracle-write-start)
                           (fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                            fq468-projection-frame-model-rows fq468-projection-native-frame-window
                            fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                            fq468-projection-select-clock-window fq468-projection-find-search-clocks
                            fq468-projection-find-search-end fq468-projection-find-row-clocks
                            fq468-projection-oracle-write-seed fq468-projection-write-frame-clocks
                            fq468-projection-write-frame-end fq468-projection-modeled-write-frame-transfers
                            fq468-projection-find-state fq468-projection-find-scan-registers-defined-p
                            fq468-projection-shifter-idle-p fq468-projection-ram-holds-model-slots
                            fq468-projection-model-scalar-rows acl2::ssv-select-exponent acl2::ssv-normalize-mixed
                            acl2::ssv-candidate acl2::nrm-clamp strip-cars strip-cdrs
                            qpw-wordsp fq468-projection-image-metadata-agrees))
           :do-not-induct t))
  :rule-classes nil)
