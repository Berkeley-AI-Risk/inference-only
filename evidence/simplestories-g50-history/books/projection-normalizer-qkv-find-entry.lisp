(in-package "SV")

(include-book "projection-normalizer-select-lower-bound" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-source-bounds" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-find-and-select-observe-the-same-controller-state
  (and (equal (fq468-projection-find-pin 'phase-seen k outs)
              (fq468-projection-fit-pin 'phase-seen k outs))
       (equal (fq468-projection-find-pin 'rows-seen k outs)
              (fq468-projection-fit-pin 'rows-seen k outs))
       (equal (fq468-projection-find-pin 'scan-seen k outs)
              (fq468-projection-fit-pin 'scan-seen k outs))
       (equal (fq468-projection-find-pin 'candidate-seen k outs)
              (fq468-projection-fit-pin 'candidate-seen k outs))
       (equal (fq468-projection-find-pin 'all-fit-seen k outs)
              (fq468-projection-fit-pin 'next-all-fit k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-fit-pin fq468-projection-find-pin fq468-frame-buffer-pin
                            (:e fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            (:e fq468-projection-normalizer-fit-pipeline-spec)
                            (:e fq468-projection-normalizer-find-clock-fsm-output-map))
                           ((:definition fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))))

(local (defthm fq468-projection-select-terminal-model-keeps-the-size-and-resets-the-index
  (let ((state (fq468-projection-select-model-state rows rows records)))
    (implies (posp rows)
             (and (equal (second state) rows) (equal (third state) 0))))
  :hints (("Goal"
           :expand ((fq468-projection-select-model-state rows rows records))
           :in-theory (e/d (fq468-projection-fit-sweep-next)
                           (fq468-projection-select-model-state fq468-projection-latest-input-word
                            fq468-projection-record-fit-exponent acl2::nrm-record-raw))
           :do-not-induct t))))

(local (defthm fq468-projection-select-state-identifies-the-find-entry-fields
  (implies (equal (fq468-projection-fit-sweep-state k outs) state)
           (and (equal (fq468-projection-find-pin 'phase-seen k outs) (first state))
                (equal (fq468-projection-find-pin 'rows-seen k outs) (second state))
                (equal (fq468-projection-find-pin 'scan-seen k outs) (third state))
                (equal (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)) (fourth state))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-fit-sweep-state)
                                 (fq468-projection-fit-pin fq468-projection-find-pin logext))))
  :rule-classes nil))

(local (defthm fq468-projection-completed-select-establishes-the-first-find-operands
  (let ((state (fq468-projection-select-model-state rows rows records)))
    (implies (and (member-equal rows '(128 256))
                  (equal (fq468-projection-fit-sweep-state k outs) state)
                  (equal (first state) 4)
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen k outs))
                  (equal (fq468-projection-fit-pin 'next-all-fit k outs) 1))
             (and (equal (fq468-projection-find-pin 'phase-seen k outs) 4)
                  (equal (fq468-projection-find-pin 'rows-seen k outs) rows)
                  (equal (fq468-projection-find-pin 'scan-seen k outs) 0)
                  (equal (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)) (fourth state))
                  (equal (fq468-projection-find-pin 'all-fit-seen k outs) 1)
                  (fq468-projection-find-scan-registers-defined-p k outs))))
  :hints (("Goal"
           :use (fq468-projection-select-terminal-model-keeps-the-size-and-resets-the-index
                 (:instance fq468-projection-select-state-identifies-the-find-entry-fields
                   (state (fq468-projection-select-model-state rows rows records))))
           :in-theory (e/d (fq468-projection-find-scan-registers-defined-p)
                           (fq468-projection-fit-pin fq468-projection-find-pin
                            fq468-projection-fit-sweep-state fq468-projection-select-model-state
                            logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-qkv-first-find-slot-still-has-the-model-word
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (word (fq468-projection-latest-input-word records 0)))
    (implies (and (natp k) (posp n) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-select-clock-window total scan envs outs))
             (and (unsigned-byte-p 58 word)
                  (equal (fq468-projection-record-slot 0 find outs) word))))
  :hints (("Goal"
           :use ((:instance fq468-qkv-every-fixed-model-slot-has-a-packed-input-word (slot 0))
                 (:instance fq468-g50-projection-normalizer-captures-the-fixed-qkv-model-frame-in-physical-ram
                   (slot 0))
                 (:instance fq468-g50-projection-select-sweep-retains-each-captured-record
                   (k (+ k (* 2 (fq468-projection-frame-clocks
                                 (fq468-qkv-native-frame-groups schedule layer job 0 image)))))
                   (slots (if (equal job 0) 256 128)) (watched 0)))
           :in-theory (disable fq468-outputs fq468-qkv-native-frame-groups
                               fq468-projection-frame-clocks fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-select-clock-window
                               fq468-projection-frame-model-rows fq468-projection-latest-input-word
                               fq468-projection-record-slot unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-decoded-model-record-has-signed-scalars
  (and (signed-byte-p 50 (acl2::nrm-record-raw word))
       (signed-byte-p 8 (acl2::nrm-record-exponent word)))
  :hints (("Goal" :in-theory (enable acl2::nrm-record-raw acl2::nrm-record-exponent)))))

(defthm fq468-qkv-every-model-row-rounds-without-fault-throughout-the-fit-search
  (let* ((total (if (equal job 0) 256 128))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (initial (fourth (fq468-projection-select-model-state total total records)))
         (word (fq468-projection-latest-input-word records slot))
         (raw (acl2::nrm-record-raw word))
         (amount (- candidate (acl2::nrm-record-exponent word))))
    (implies (and (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (natp slot) (< slot total)
                  (integerp candidate) (<= initial candidate) (<= candidate 31))
             (and (not (fq468-shift-fault raw amount))
                  (equal (logext 64 (fq468-shift-word raw amount))
                         (acl2::ssv-rne-shift raw amount)))))
  :hints (("Goal"
           :use (fq468-qkv-each-fixed-model-word-has-a-bounded-source-exponent
                 (:instance fq468-projection-select-candidate-bounds-the-first-fit-of-every-visited-record
                   (slots (if (equal job 0) 256 128)) (rows (if (equal job 0) 256 128)) (watched slot)
                   (records (fq468-projection-frame-model-rows
                             (fq468-qkv-native-frame-groups schedule layer job 0 image)
                             0 (if (equal job 0) 256 128) xs input-exp)))
                 (:instance fq468-projection-at-or-above-first-fit-returns-exact-scalar-rounding
                   (cand candidate)
                   (raw (acl2::nrm-record-raw (fq468-projection-latest-input-word
                         (fq468-projection-frame-model-rows
                          (fq468-qkv-native-frame-groups schedule layer job 0 image)
                          0 (if (equal job 0) 256 128) xs input-exp) slot)))
                   (exp (acl2::nrm-record-exponent (fq468-projection-latest-input-word
                         (fq468-projection-frame-model-rows
                          (fq468-qkv-native-frame-groups schedule layer job 0 image)
                          0 (if (equal job 0) 256 128) xs input-exp) slot)))))
           :in-theory (e/d (fq468-projection-source-exponent-p fq468-projection-record-fit-exponent)
                           (fq468-qkv-native-frame-groups fq468-projection-frame-model-rows
                            fq468-projection-select-model-state fq468-projection-latest-input-word
                            qpw-wordsp fq468-projection-image-metadata-agrees acl2::nrm-record-raw
                            acl2::nrm-record-exponent acl2::nrm-fit-length acl2::nrm-first-fit
                            fq468-shift-fault fq468-shift-word acl2::ssv-rne-shift logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-qkv-select-provides-the-complete-first-fit-operands
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (state (fq468-projection-select-model-state total total records))
         (word (fq468-projection-latest-input-word records 0)))
    (implies (and (natp k) (posp n) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  (equal (first state) 4))
             (and (equal (fq468-projection-find-pin 'phase-seen find outs) 4)
                  (equal (fq468-projection-find-pin 'rows-seen find outs) total)
                  (equal (fq468-projection-find-pin 'scan-seen find outs) 0)
                  (equal (logext 8 (fq468-projection-find-pin 'candidate-seen find outs))
                         (fourth state))
                  (equal (fq468-projection-find-pin 'all-fit-seen find outs) 1)
                  (fq468-projection-find-scan-registers-defined-p find outs)
                  (equal (fq468-projection-record-slot 0 find outs) word)
                  (unsigned-byte-p 58 word))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-select-sweep-installs-the-complete-model-state
                 fq468-projection-qkv-first-find-slot-still-has-the-model-word
                 (:instance fq468-projection-completed-select-establishes-the-first-find-operands
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                            (* 8 (if (equal job 0) 256 128))))
                    (outs (fq468-outputs envs initst))
                    (rows (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))))
           :in-theory (disable fq468-outputs fq468-projection-frame-clocks fq468-qkv-native-frame-groups
                               fq468-projection-native-frame-window fq468-projection-ordered-capture-window
                               fq468-projection-final-capture-clock fq468-projection-select-clock-window
                               fq468-projection-fit-sweep-state fq468-projection-select-model-state
                               fq468-projection-frame-model-rows fq468-projection-latest-input-word
                               fq468-projection-fit-pin fq468-projection-find-pin fq468-projection-record-slot
                               fq468-projection-find-scan-registers-defined-p unsigned-byte-p logext)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-fixed-qkv-first-fit-check-uses-the-model-row-and-candidate
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (find (+ scan (* 8 total)))
         (state (fq468-projection-select-model-state total total records))
         (candidate (fourth state))
         (word (fq468-projection-latest-input-word records 0))
         (rounded (acl2::ssv-rne-shift (acl2::nrm-record-raw word)
                                      (- candidate (acl2::nrm-record-exponent word)))))
    (implies (and (natp k) (posp n) (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  (equal (first state) 4)
                  (fq468-projection-find-row-clocks find envs outs)
                  (fq468-projection-shifter-idle-p find outs))
             (and (equal (fq468-projection-find-state (+ 12 find) outs)
                         (fq468-projection-find-evaluate-row total 0 candidate 1 rounded))
                  (fq468-projection-find-scan-registers-defined-p (+ 12 find) outs)
                  (fq468-projection-shifter-idle-p (+ 12 find) outs))))
  :hints (("Goal"
           :use (fq468-projection-qkv-select-provides-the-complete-first-fit-operands
                 (:instance fq468-qkv-each-fixed-model-word-has-a-bounded-source-exponent (slot 0))
                 (:instance fq468-projection-select-candidate-bounds-the-first-fit-of-every-visited-record
                    (slots (if (equal job 0) 256 128)) (rows (if (equal job 0) 256 128))
                    (watched 0)
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp)))
                 (:instance fq468-g50-projection-find-row-checks-the-exact-rounded-scalar
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                            (* 8 (if (equal job 0) 256 128))))))
           :in-theory (e/d (fq468-projection-source-exponent-p)
                           (fq468-outputs fq468-projection-frame-clocks fq468-qkv-native-frame-groups
                            fq468-projection-native-frame-window fq468-projection-ordered-capture-window
                            fq468-projection-final-capture-clock fq468-projection-select-clock-window
                            fq468-projection-fit-sweep-state fq468-projection-select-model-state
                            fq468-projection-frame-model-rows fq468-projection-latest-input-word
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-projection-record-slot
                            fq468-projection-find-row-clocks fq468-projection-shifter-idle-p
                            fq468-projection-find-scan-registers-defined-p fq468-projection-record-fit-exponent
                            fq468-projection-find-state fq468-projection-find-evaluate-row
                            qpw-wordsp fq468-projection-image-metadata-agrees acl2::nrm-record-raw
                            acl2::nrm-record-exponent acl2::ssv-rne-shift unsigned-byte-p logext))
           :do-not-induct t))
  :rule-classes nil)
