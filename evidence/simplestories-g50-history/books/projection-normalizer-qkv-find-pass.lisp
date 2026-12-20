(in-package "SV")

(include-book "projection-normalizer-qkv-find-entry" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-pass" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-positive-find-pass-qualifies-the-first-row
  (implies (and (posp rows) (natp k) (fq468-projection-find-pass-clocks rows k envs outs))
           (fq468-projection-find-row-clocks k envs outs))
  :hints (("Goal"
           :induct (fq468-projection-find-pass-clocks rows k envs outs)
           :in-theory (disable fq468-projection-find-row-clocks)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-projection-qualified-find-entry-shows-no-fault
  (implies (fq468-projection-find-row-clocks k envs outs)
           (equal (fq468-projection-find-pin 'fault-seen k outs) 0))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-find-row-clocks fq468-projection-fit-live-clock
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-frame-buffer-pin
                            (:e fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            (:e fq468-projection-normalizer-fit-pipeline-spec)
                            (:e fq468-projection-normalizer-fit-pipeline-fsm-constraints)
                            (:e fq468-projection-normalizer-find-clock-fsm-output-map))
                           ((:definition fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            fq468-clock fq468-projection-shift-step-clock
                            fq468-projection-shift-clock-window lhs-eval-zx lhs-eval-zx-of-cons nth
                            unsigned-byte-p))))
  :rule-classes nil))

(defthm fq468-g50-projection-fixed-qkv-select-initializes-the-frame-fit-prefix
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (state (fq468-projection-select-model-state total total records)))
    (implies (and (natp k) (posp n) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  (equal (first state) 4)
                  (fq468-projection-find-row-clocks find envs outs)
                  (fq468-projection-shifter-idle-p find outs))
             (fq468-projection-find-pass-prefix 0 total (fourth state) find records outs)))
  :hints (("Goal"
           :use (fq468-projection-qkv-select-provides-the-complete-first-fit-operands
                 fq468-g50-projection-fixed-qkv-frame-survives-the-complete-select-sweep
                 (:instance fq468-projection-qualified-find-entry-shows-no-fault
                   (k (+ k (* 2 (fq468-projection-frame-clocks
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                         (* 8 (if (equal job 0) 256 128))))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-find-pass-entry-initializes-the-fit-prefix
                   (k (+ k (* 2 (fq468-projection-frame-clocks
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                         (* 8 (if (equal job 0) 256 128))))
                   (outs (fq468-outputs envs initst)) (rows (if (equal job 0) 256 128))
                   (candidate (fourth (fq468-projection-select-model-state
                               (if (equal job 0) 256 128) (if (equal job 0) 256 128)
                               (fq468-projection-frame-model-rows
                                (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                0 (if (equal job 0) 256 128) xs input-exp))))
                   (records (fq468-projection-frame-model-rows
                             (fq468-qkv-native-frame-groups schedule layer job 0 image)
                             0 (if (equal job 0) 256 128) xs input-exp))))
           :in-theory (e/d (fq468-projection-find-state)
                           (fq468-outputs fq468-projection-frame-clocks fq468-qkv-native-frame-groups
                            fq468-projection-native-frame-window fq468-projection-ordered-capture-window
                            fq468-projection-final-capture-clock fq468-projection-select-clock-window
                            fq468-projection-select-model-state fq468-projection-frame-model-rows
                            fq468-projection-find-row-clocks fq468-projection-find-pin
                            fq468-projection-find-pass-prefix fq468-projection-shifter-idle-p
                            fq468-projection-find-scan-registers-defined-p
                            fq468-projection-ram-holds-model-slots logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-fixed-qkv-find-pass-decides-the-captured-model-frame-fit
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (after (+ find (* 12 total)))
         (state (fq468-projection-select-model-state total total records))
         (candidate (fourth state))
         (scalars (fq468-projection-model-scalar-rows total 0 records))
         (fits (acl2::ssv-fits (strip-cars scalars) (strip-cdrs scalars) candidate)))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  (equal (first state) 4)
                  (fq468-projection-shifter-idle-p find outs)
                  (fq468-projection-find-pass-clocks total find envs outs))
             (and (equal (fq468-projection-find-state after outs)
                         (cond (fits (list 7 total 0 candidate 1 0))
                               ((equal candidate 31) (list 15 total 0 31 0 1))
                               (t (list 4 total 0 (+ 1 candidate) 1 0))))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots total after records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-select-initializes-the-frame-fit-prefix
                 (:instance fq468-projection-positive-find-pass-qualifies-the-first-row
                   (rows (if (equal job 0) 256 128)) (outs (fq468-outputs envs initst))
                   (k (+ k (* 2 (fq468-projection-frame-clocks
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                         (* 8 (if (equal job 0) 256 128)))))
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
                 (:instance fq468-g50-projection-complete-find-pass-decides-the-exact-frame-fit
                   (rows (if (equal job 0) 256 128))
                   (k (+ k (* 2 (fq468-projection-frame-clocks
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                         (* 8 (if (equal job 0) 256 128))))
                   (records (fq468-projection-frame-model-rows
                             (fq468-qkv-native-frame-groups schedule layer job 0 image)
                             0 (if (equal job 0) 256 128) xs input-exp))
                   (candidate (fourth (fq468-projection-select-model-state
                               (if (equal job 0) 256 128) (if (equal job 0) 256 128)
                               (fq468-projection-frame-model-rows
                                (fq468-qkv-native-frame-groups schedule layer job 0 image)
                                0 (if (equal job 0) 256 128) xs input-exp))))))
           :in-theory (disable fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-clocks
                               fq468-projection-frame-model-rows fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-final-capture-clock
                               fq468-projection-select-model-state fq468-projection-select-clock-window
                               fq468-projection-find-pass-prefix fq468-projection-find-state
                               fq468-projection-find-pass-clocks fq468-projection-find-row-clocks
                               fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                               fq468-projection-ram-holds-model-slots fq468-projection-find-words-in-shift-domain
                               fq468-projection-model-scalar-rows acl2::ssv-fits strip-cars strip-cdrs
                               qpw-wordsp fq468-projection-image-metadata-agrees)
           :do-not-induct t))
  :rule-classes nil)
