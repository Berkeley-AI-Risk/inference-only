(in-package "SV")

(include-book "projection-normalizer-qkv-select-sweep" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-record-first-fit-is-a-bounded-integer
  (and (integerp (fq468-projection-record-fit-exponent record))
       (<= -32 (fq468-projection-record-fit-exponent record))
       (<= (fq468-projection-record-fit-exponent record) 31))
  :hints (("Goal" :in-theory (e/d (fq468-projection-record-fit-exponent acl2::nrm-first-fit
                                    acl2::nrm-fit-length)
                                   (acl2::nrm-record-raw acl2::nrm-record-exponent integer-length abs))))))

(local (defthm fq468-projection-zero-record-first-fit-is-minus-32
  (implies (equal (acl2::nrm-record-raw record) 0)
           (equal (fq468-projection-record-fit-exponent record) -32))
  :hints (("Goal" :in-theory (e/d (fq468-projection-record-fit-exponent acl2::nrm-first-fit)
                                 (acl2::nrm-record-raw acl2::nrm-record-exponent acl2::nrm-fit-length))))))

(local (defthm fq468-projection-select-candidate-has-a-range-and-an-empty-case
  (let* ((state (fq468-projection-select-model-state slots rows records))
         (candidate (fourth state)))
    (implies (and (natp slots) (posp rows) (<= slots rows))
             (and (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (or (equal (fifth state) 0) (equal (fifth state) 1))
                  (implies (and (< slots rows) (equal (fifth state) 0))
                           (equal candidate -32)))))
  :hints (("Goal"
           :induct (fq468-projection-select-model-state slots rows records)
           :in-theory (e/d (fq468-projection-fit-sweep-next)
                           (fq468-projection-latest-input-word fq468-projection-record-fit-exponent
                            acl2::nrm-record-raw))
           :do-not '(generalize eliminate-destructors)))))

(local (defthm fq468-projection-select-keeps-previous-bounds-and-includes-its-new-row
  (let* ((prior (fq468-projection-select-model-state slot rows records))
         (after (fq468-projection-select-model-state (+ 1 slot) rows records))
         (word (fq468-projection-latest-input-word records slot)))
    (implies (and (natp slot) (posp rows) (< slot rows))
             (and (<= (fourth prior) (fourth after))
                  (<= (fq468-projection-record-fit-exponent word) (fourth after)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-select-candidate-has-a-range-and-an-empty-case
                    (slots slot)))
           :expand ((fq468-projection-select-model-state (+ 1 slot) rows records))
           :in-theory (e/d (fq468-projection-fit-sweep-next)
                           (fq468-projection-select-model-state fq468-projection-latest-input-word
                            fq468-projection-record-fit-exponent acl2::nrm-record-raw
                            fq468-projection-select-candidate-has-a-range-and-an-empty-case))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-select-candidate-bounds-the-first-fit-of-every-visited-record
  (let* ((state (fq468-projection-select-model-state slots rows records))
         (candidate (fourth state))
         (word (fq468-projection-latest-input-word records watched)))
    (implies (and (natp watched) (< watched slots) (natp slots) (posp rows) (<= slots rows))
             (and (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (<= (fq468-projection-record-fit-exponent word) candidate))))
  :hints (("Goal"
           :induct (fq468-projection-select-model-state slots rows records)
           :in-theory (disable (:definition fq468-projection-select-model-state)
                               fq468-projection-latest-input-word fq468-projection-record-fit-exponent)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-select-keeps-previous-bounds-and-includes-its-new-row
                    (slot (1- slots))))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-observed-select-candidate-is-the-fourth-state-field
  (implies (equal (fq468-projection-fit-sweep-state k outs) state)
           (equal (logext 8 (fq468-projection-fit-pin 'candidate-seen k outs))
                  (fourth state)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-fit-sweep-state)
                                 (fq468-projection-fit-pin logext))))
  :rule-classes nil))

(defthm fq468-g50-projection-completed-qkv-select-candidate-bounds-every-model-row
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (after (+ scan (* 8 total)))
         (candidate (logext 8 (fq468-projection-fit-pin 'candidate-seen after outs)))
         (word (fq468-projection-latest-input-word records slot)))
    (implies (and (natp k) (posp n) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs)
                  (natp slot) (< slot total))
             (and (<= -32 candidate) (<= candidate 31)
                  (<= (fq468-projection-record-fit-exponent word) candidate))))
  :hints (("Goal"
           :use (fq468-g50-projection-fixed-qkv-select-sweep-installs-the-complete-model-state
                 (:instance fq468-projection-observed-select-candidate-is-the-fourth-state-field
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))
                            (* 8 (if (equal job 0) 256 128))))
                    (outs (fq468-outputs envs initst))
                    (state (fq468-projection-select-model-state
                            (if (equal job 0) 256 128) (if (equal job 0) 256 128)
                            (fq468-projection-frame-model-rows
                             (fq468-qkv-native-frame-groups schedule layer job 0 image)
                             0 (if (equal job 0) 256 128) xs input-exp))))
                 (:instance fq468-projection-select-candidate-bounds-the-first-fit-of-every-visited-record
                    (watched slot) (slots (if (equal job 0) 256 128)) (rows (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))))
           :in-theory (disable fq468-projection-fit-sweep-state
                            fq468-outputs fq468-projection-frame-clocks fq468-qkv-native-frame-groups
                            fq468-projection-native-frame-window fq468-projection-ordered-capture-window
                            fq468-projection-final-capture-clock fq468-projection-select-clock-window
                            fq468-projection-frame-model-rows fq468-projection-fit-pin
                            fq468-projection-select-model-state fq468-projection-latest-input-word
                            fq468-projection-record-fit-exponent logext unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
