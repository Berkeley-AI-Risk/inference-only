(in-package "SV")

(include-book "projection-normalizer-captured-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-noncapture" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-select-slot-clocks (k envs outs)
  (and (fq468-projection-fit-live-clock k envs outs)
       (fq468-projection-fit-live-clock (+ 2 k) envs outs)
       (fq468-projection-fit-live-clock (+ 4 k) envs outs)
       (fq468-projection-fit-live-clock (+ 6 k) envs outs)))

(defun fq468-projection-select-clock-window (slots k envs outs)
  (if (zp slots)
      t
    (and (fq468-projection-select-clock-window (1- slots) k envs outs)
         (fq468-projection-select-slot-clocks (+ k (* 8 (1- slots))) envs outs))))

(local (defthm fq468-projection-fit-clock-also-qualifies-the-ram
  (implies (fq468-projection-fit-live-clock k envs outs)
           (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs))
  :hints (("Goal" :in-theory (enable fq468-projection-fit-live-clock
                                    fq468-projection-normalizer-record-ram-fsm-constraints
                                    fq468-projection-normalizer-fit-pipeline-fsm-constraints)))))

(local (defthm fq468-projection-select-slot-preserves-a-known-record
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-projection-record-slot watched k outs)))
    (implies (and (fq468-projection-select-slot-clocks k envs outs)
                  (unsigned-byte-p 10 watched) (< watched 682) (integerp before))
             (equal (fq468-projection-record-slot watched (+ 8 k) outs) before)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-fit-clock-preserves-a-known-record (slot watched))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 2 k)))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 4 k)))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 6 k))))
           :in-theory (e/d (fq468-projection-select-slot-clocks)
                           (fq468-outputs fq468-projection-fit-live-clock
                            fq468-projection-record-slot unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-select-sweep-retains-each-captured-record
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-projection-record-slot watched k outs)))
    (implies (and (natp slots) (natp k) (unsigned-byte-p 10 watched) (< watched 682)
                  (integerp before)
                  (fq468-projection-select-clock-window slots k envs outs))
             (equal (fq468-projection-record-slot watched (+ k (* 8 slots)) outs) before)))
  :hints (("Goal"
           :induct (fq468-projection-select-clock-window slots k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-select-slot-clocks
                               fq468-projection-record-slot unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-select-slot-preserves-a-known-record
                    (k (+ k (* 8 (1- slots))))))
           :do-not-induct t))
  :rule-classes nil)

; Both the captured RAM and the model sweep refer to the same ordered records.
(defun fq468-projection-ram-holds-model-slots (count k records outs)
  (if (zp count)
      t
    (let* ((slot (1- count)) (word (fq468-projection-latest-input-word records slot)))
      (and (unsigned-byte-p 58 word)
           (equal (fq468-projection-record-slot slot k outs) word)
           (fq468-projection-ram-holds-model-slots slot k records outs)))))

(local (defthm fq468-projection-model-ram-supplies-an-indexed-slot
  (let ((word (fq468-projection-latest-input-word records slot)))
    (implies (and (natp slot) (natp count) (< slot count)
                  (fq468-projection-ram-holds-model-slots count k records outs))
             (and (unsigned-byte-p 58 word)
                  (equal (fq468-projection-record-slot slot k outs) word))))
  :hints (("Goal" :induct (fq468-projection-ram-holds-model-slots count k records outs)
           :in-theory (disable fq468-projection-latest-input-word
                               fq468-projection-record-slot unsigned-byte-p)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defun fq468-projection-select-model-state (slots rows records)
  (if (zp slots)
      (list 2 rows 0 -32 0)
    (let* ((slot (1- slots))
           (prior (fq468-projection-select-model-state slot rows records))
           (word (fq468-projection-latest-input-word records slot)))
      (fq468-projection-fit-sweep-next rows slot (fourth prior) (fifth prior)
                                       (fq468-projection-record-fit-exponent word)
                                       (if (equal (acl2::nrm-record-raw word) 0) 1 0)))))

(local (defthm fq468-projection-select-model-state-of-zero
  (equal (fq468-projection-select-model-state 0 rows records) (list 2 rows 0 -32 0))
  :hints (("Goal" :expand ((fq468-projection-select-model-state 0 rows records))))))

(local (defthm fq468-projection-model-select-state-has-its-prefix-index
  (let ((state (fq468-projection-select-model-state slots rows records)))
    (implies (and (natp slots) (< slots rows))
             (and (equal (first state) 2)
                  (equal (second state) rows)
                  (equal (third state) slots)
                  (unsigned-byte-p 1 (fifth state)))))
  :hints (("Goal"
           :expand ((fq468-projection-select-model-state slots rows records))
           :in-theory (e/d (fq468-projection-fit-sweep-next unsigned-byte-p)
                           (fq468-projection-select-model-state
                            fq468-projection-latest-input-word
                            fq468-projection-record-fit-exponent acl2::nrm-record-raw))
           :do-not-induct t))))

(local (defthm fq468-projection-select-state-observes-its-physical-registers
  (implies (equal (fq468-projection-fit-sweep-state k outs) state)
           (and (equal (first state) (fq468-projection-fit-pin 'phase-seen k outs))
                (equal (second state) (fq468-projection-fit-pin 'rows-seen k outs))
                (equal (third state) (fq468-projection-fit-pin 'scan-seen k outs))
                (equal (fourth state) (logext 8 (fq468-projection-fit-pin 'candidate-seen k outs)))
                (equal (fifth state) (fq468-projection-fit-pin 'nonzero-seen k outs))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-fit-sweep-state)
                                 (fq468-projection-fit-pin logext))))
  :rule-classes nil))

(local (defthm fq468-projection-select-observation-identifies-the-physical-operands
  (let ((state (fq468-projection-select-model-state slot rows records)))
    (implies (and (natp slot) (< slot rows)
                  (equal (fq468-projection-fit-sweep-state k outs) state))
             (and (equal (fq468-projection-fit-pin 'phase-seen k outs) 2)
                  (equal (fq468-projection-fit-pin 'rows-seen k outs) rows)
                  (equal (fq468-projection-fit-pin 'scan-seen k outs) slot)
                  (equal (logext 8 (fq468-projection-fit-pin 'candidate-seen k outs)) (fourth state))
                  (equal (fq468-projection-fit-pin 'nonzero-seen k outs) (fifth state)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-select-state-observes-its-physical-registers
                    (state (fq468-projection-select-model-state slot rows records)))
                 (:instance fq468-projection-model-select-state-has-its-prefix-index (slots slot)))
           :in-theory (disable fq468-projection-fit-sweep-state fq468-projection-fit-pin
                               fq468-projection-select-model-state logext unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-select-observed-operands-are-legal
  (implies (and (natp slot) (< slot rows) (unsigned-byte-p 10 rows) (<= rows 682)
                (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen k outs))
                (equal (fq468-projection-fit-sweep-state k outs)
                       (fq468-projection-select-model-state slot rows records)))
           (fq468-projection-fit-sweep-operands-p k outs))
  :hints (("Goal"
           :use (fq468-projection-select-observation-identifies-the-physical-operands
                 (:instance fq468-projection-model-select-state-has-its-prefix-index (slots slot)))
           :in-theory (e/d (fq468-projection-fit-sweep-operands-p unsigned-byte-p)
                           (fq468-projection-fit-sweep-state fq468-projection-fit-pin
                            fq468-projection-select-model-state logext))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-model-select-state-advances-one-word
  (let* ((prior (fq468-projection-select-model-state slot rows records))
         (word (fq468-projection-latest-input-word records slot)))
    (implies (natp slot)
             (equal (fq468-projection-select-model-state (+ 1 slot) rows records)
                    (fq468-projection-fit-sweep-next rows slot (fourth prior) (fifth prior)
                                                    (fq468-projection-record-fit-exponent word)
                                                    (if (equal (acl2::nrm-record-raw word) 0) 1 0)))))
  :hints (("Goal"
           :expand ((fq468-projection-select-model-state (+ 1 slot) rows records))
           :in-theory (disable fq468-projection-select-model-state fq468-projection-fit-sweep-next
                               fq468-projection-latest-input-word fq468-projection-record-fit-exponent
                               acl2::nrm-record-raw)))
  :rule-classes nil))

(local (defthm fq468-projection-select-model-index-fits-the-physical-address
  (implies (and (natp slot) (< slot rows) (<= rows 682))
           (and (unsigned-byte-p 10 slot) (< slot 682)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))
  :rule-classes nil))

(local (defthm fq468-projection-select-step-uses-the-unchanged-model-slot
  (let* ((outs (fq468-outputs envs initst))
         (read (+ k (* 8 slot)))
         (after (+ 8 read)))
    (implies (and (natp k) (natp slot) (< slot rows) (unsigned-byte-p 10 rows) (<= rows 682)
                  (fq468-projection-ram-holds-model-slots rows k records outs)
                  (fq468-projection-select-clock-window slot k envs outs)
                  (fq468-projection-select-slot-clocks read envs outs)
                  (equal (fq468-projection-fit-sweep-state read outs)
                         (fq468-projection-select-model-state slot rows records))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen read outs)))
             (and (equal (fq468-projection-fit-sweep-state after outs)
                         (fq468-projection-select-model-state (+ 1 slot) rows records))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen after outs))
                  (implies (equal (+ 1 slot) rows)
                           (equal (fq468-projection-fit-pin 'next-all-fit after outs) 1)))))
  :hints (("Goal"
           :use (fq468-projection-select-model-index-fits-the-physical-address
                 (:instance fq468-projection-model-ram-supplies-an-indexed-slot
                    (count rows) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-select-sweep-retains-each-captured-record
                    (watched slot) (slots slot))
                 (:instance fq468-projection-select-observation-identifies-the-physical-operands
                    (k (+ k (* 8 slot))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-select-observed-operands-are-legal
                    (k (+ k (* 8 slot))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-fit-clock-also-qualifies-the-ram
                    (k (+ k (* 8 slot))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-select-scan-folds-the-addressed-physical-record
                    (k (+ k (* 8 slot))))
                 fq468-projection-model-select-state-advances-one-word)
           :in-theory (e/d (fq468-projection-select-slot-clocks)
                           (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-select-clock-window fq468-projection-ram-holds-model-slots
                            fq468-projection-fit-pin fq468-projection-fit-sweep-state
                            fq468-projection-fit-sweep-operands-p fq468-projection-select-model-state
                            fq468-projection-fit-sweep-next fq468-projection-record-slot
                            fq468-projection-latest-input-word fq468-projection-record-fit-exponent
                            acl2::nrm-record-raw logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-select-sweep-follows-the-captured-model-records
  (let* ((outs (fq468-outputs envs initst))
         (after (+ k (* 8 slots))))
    (implies (and (natp k) (natp slots) (posp rows) (unsigned-byte-p 10 rows)
                  (<= slots rows) (<= rows 682)
                  (fq468-projection-ram-holds-model-slots rows k records outs)
                  (equal (fq468-projection-fit-sweep-state k outs) (list 2 rows 0 -32 0))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen k outs))
                  (fq468-projection-select-clock-window slots k envs outs))
             (and (equal (fq468-projection-fit-sweep-state after outs)
                         (fq468-projection-select-model-state slots rows records))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen after outs))
                  (implies (equal slots rows)
                           (equal (fq468-projection-fit-pin 'next-all-fit after outs) 1)))))
  :hints (("Goal"
           :induct (fq468-projection-select-clock-window slots k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-select-slot-clocks
                               fq468-projection-ram-holds-model-slots fq468-projection-fit-pin
                               fq468-projection-fit-sweep-state fq468-projection-select-model-state
                               unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-select-step-uses-the-unchanged-model-slot (slot (1- slots))))
           :do-not-induct t))
  :rule-classes nil)
