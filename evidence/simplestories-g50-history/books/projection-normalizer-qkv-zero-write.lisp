(in-package "SV")

(include-book "projection-normalizer-select-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-scalar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-oracle-exponent" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-zero-select-qualifies-the-write-scan
  (implies (and (member-equal rows '(128 256))
                (equal (fq468-projection-fit-sweep-state k outs) (list 7 rows 0 0 0))
                (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen k outs))
                (equal (fq468-projection-fit-pin 'next-all-fit k outs) 1)
                (fq468-projection-fit-live-clock k envs outs))
           (and (equal (fq468-projection-find-state k outs) (list 7 rows 0 0 1 0))
                (fq468-projection-find-scan-registers-defined-p k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-fit-sweep-state fq468-projection-find-state
                            fq468-projection-fit-live-clock fq468-projection-find-scan-registers-defined-p
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-frame-buffer-pin
                            (:e fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            (:e fq468-projection-normalizer-fit-pipeline-spec)
                            (:e fq468-projection-normalizer-fit-pipeline-fsm-constraints)
                            (:e fq468-projection-normalizer-find-clock-fsm-output-map))
                           ((:definition fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            fq468-clock lhs-eval-zx lhs-eval-zx-of-cons nth logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-fixed-qkv-zero-frame-starts-write-at-exponent-zero
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (write (+ scan (* 8 total)))
         (scalars (fq468-projection-model-scalar-rows total 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  (not (acl2::ssv-candidate values exps))
                  (fq468-projection-find-row-clocks write envs outs))
             (and (equal (fq468-projection-find-state write outs) (list 7 total 0 0 1 0))
                  (fq468-projection-find-scan-registers-defined-p write outs)
                  (fq468-projection-ram-holds-model-slots total write records outs)
                  (equal (acl2::ssv-select-exponent values exps) 0)
                  (acl2::ssv-fits values exps 0)
                  (fq468-projection-find-words-in-shift-domain total records 0))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-select-sweep-installs-the-complete-model-state
                 fq468-g50-projection-fixed-qkv-frame-survives-the-complete-select-sweep
                 (:instance fq468-projection-zero-select-qualifies-the-write-scan
                    (rows (if (equal job 0) 256 128)) (outs (fq468-outputs envs initst))
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                          (* 8 (if (equal job 0) 256 128)))))
                 (:instance fq468-projection-complete-select-model-supplies-the-scalar-entry-state
                    (rows (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp)))
                 (:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                    (count (if (equal job 0) 256 128)) (slot 0)
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp)))
                 (:instance fq468-qkv-model-frame-stays-in-shift-domain-at-or-above-select
                    (count (if (equal job 0) 256 128)) (candidate 0))
                 (:instance fq468-projection-oracle-exponent-matches-the-guarded-upward-search
                    (values (strip-cars (fq468-projection-model-scalar-rows
                             (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                             (fq468-qkv-native-frame-groups schedule layer job 0 image)
                             0 (if (equal job 0) 256 128) xs input-exp))))
                    (exps (strip-cdrs (fq468-projection-model-scalar-rows
                           (if (equal job 0) 256 128) 0 (fq468-projection-frame-model-rows
                           (fq468-qkv-native-frame-groups schedule layer job 0 image)
                           0 (if (equal job 0) 256 128) xs input-exp))))))
           :in-theory (e/d (fq468-projection-find-row-clocks)
                           (fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                            fq468-projection-frame-model-rows fq468-projection-native-frame-window
                            fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                            fq468-projection-select-model-state fq468-projection-fit-sweep-state
                            fq468-projection-select-clock-window fq468-projection-fit-pin
                            fq468-projection-fit-live-clock fq468-clock fq468-projection-shift-step-clock
                            fq468-projection-shift-clock-window fq468-projection-find-state
                            fq468-projection-find-scan-registers-defined-p fq468-projection-ram-holds-model-slots
                            fq468-projection-find-words-in-shift-domain fq468-projection-model-scalar-rows
                            acl2::ssv-candidate acl2::ssv-select-exponent acl2::ssv-fits acl2::nrm-rows-p
                            unsigned-byte-p strip-cars strip-cdrs qpw-wordsp fq468-projection-image-metadata-agrees))
           :do-not-induct t))
  :rule-classes nil)
