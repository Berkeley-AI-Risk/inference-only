(in-package "SV")

(include-book "embedding-tied-metadata-reader-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-metadata-format"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-tied-metadata-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-tied-metadata-reader-fsm-output-map))) (nth k outs)))

(defund fq468-tied-metadata-reset-released (k envs outs)
  (and (fq468-clock (fq468-tied-metadata-reader-fsm-constraints) k envs outs)
       (equal (fq468-tied-metadata-pin 'reset-seen k outs) 1)
       (equal (fq468-tied-metadata-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-tied-metadata-pin 'after-reset-seen (+ 2 k) outs) 1)
       (equal (fq468-tied-metadata-pin 'clear-seen k outs) 0)
       (equal (fq468-tied-metadata-pin 'rise-clear-seen (+ 1 k) outs) 0)))

(defund fq468-tied-metadata-live-sample (phase k outs)
  (and (equal (fq468-tied-metadata-pin 'phase-seen k outs) phase)
       (equal (fq468-tied-metadata-pin 'lock-seen k outs) 1)
       (equal (fq468-tied-metadata-pin 'clear-seen k outs) 0)
       (equal (fq468-tied-metadata-pin 'upstream-seen k outs) 0)
       (equal (fq468-tied-metadata-pin 'fail-seen k outs) 0)))

(defund fq468-tied-metadata-capture-clock (k envs outs)
  (and (fq468-tied-metadata-reset-released k envs outs)
       (fq468-tied-metadata-live-sample 2 k outs)
       (equal (fq468-tied-metadata-pin 'start-seen k outs) 0)
       (equal (fq468-tied-metadata-pin 'outstanding-seen k outs) 1)
       (equal (fq468-tied-metadata-pin 'response-seen k outs) 1)
       (equal (fq468-tied-metadata-pin 'error-seen k outs) 0)
       (equal (fq468-tied-metadata-pin 'take-word-seen k outs) 1)
       (equal (fq468-tied-metadata-pin 'rise-take-seen (+ 1 k) outs) 1)
       (equal (fq468-tied-metadata-pin 'rise-word-seen (+ 1 k) outs) (fq468-tied-metadata-pin 'word-seen k outs))
       (unsigned-byte-p 19 (fq468-tied-metadata-pin 'base-seen k outs))
       (unsigned-byte-p 3 (fq468-tied-metadata-pin 'word-index-seen k outs))))

(defun fq468-tied-metadata-emission-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-tied-metadata-reset-released k envs outs)
         (equal (fq468-tied-metadata-pin 'phase-seen k outs) 3)
         (equal (fq468-tied-metadata-pin 'rise-phase-seen (+ 1 k) outs) 3)
         (fq468-tied-metadata-emission-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-tied-metadata-clock-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-capture-clock-installs-its-response
  (let* ((outs (fq468-outputs envs initst))
         (word (fq468-tied-metadata-pin 'word-seen k outs)))
    (implies (and (fq468-tied-metadata-capture-clock k envs outs) (unsigned-byte-p 256 word))
             (equal (fq468-tied-metadata-pin 'saved-seen (+ 2 k) outs) word)))
  :hints (("Goal"
           :use (fq468-tied-metadata-clock-indices
                 (:instance fq468-g50-accepted-tied-metadata-response-latches-the-physical-word
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-tied-metadata-capture-clock fq468-tied-metadata-reset-released
                            fq468-tied-metadata-live-sample fq468-tied-metadata-pin fq468-outputs fq468-clock
                            fq468-tied-metadata-reader-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-tied-metadata-keeps-the-word-through-one-emission-clock
  (let* ((outs (fq468-outputs envs initst))
         (saved (fq468-tied-metadata-pin 'saved-seen k outs)))
    (implies (and (fq468-tied-metadata-reset-released k envs outs)
                  (equal (fq468-tied-metadata-pin 'phase-seen k outs) 3)
                  (equal (fq468-tied-metadata-pin 'rise-phase-seen (+ 1 k) outs) 3)
                  (unsigned-byte-p 256 saved))
             (equal (fq468-tied-metadata-pin 'saved-seen (+ 2 k) outs) saved)))
  :hints (("Goal"
           :use (fq468-tied-metadata-clock-indices
                 (:instance fq468-g50-tied-metadata-emission-holds-the-captured-response-word
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-tied-metadata-reset-released fq468-tied-metadata-pin fq468-outputs fq468-clock
                            fq468-tied-metadata-reader-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-emission-window-retains-the-accepted-word
  (let* ((outs (fq468-outputs envs initst))
         (saved (fq468-tied-metadata-pin 'saved-seen k outs)))
    (implies (and (fq468-tied-metadata-emission-window n k envs outs) (unsigned-byte-p 256 saved))
             (equal (fq468-tied-metadata-pin 'saved-seen (fq468-after-clocks n k) outs) saved)))
  :hints (("Goal" :induct (fq468-tied-metadata-emission-window n k envs (fq468-outputs envs initst))
           :in-theory (enable fq468-tied-metadata-emission-window fq468-after-clocks)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-tied-metadata-keeps-the-word-through-one-emission-clock :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-tied-metadata-live-sample-decodes-its-saved-word
  (let* ((outs (fq468-outputs envs initst))
         (group (fq468-tied-metadata-pin 'group-seen k outs))
         (word-index (fq468-tied-metadata-pin 'word-index-seen k outs))
         (record-index (fq468-tied-metadata-pin 'record-index-seen k outs))
         (lanes (fq468-tied-metadata-pin 'lanes-seen k outs))
         (lane (+ (* 8 word-index) record-index))
         (word (fq468-tied-metadata-pin 'saved-seen k outs))
         (record (loghead 32 (logtail (* 32 record-index) word)))
         (scale (loghead 16 (logtail 8 record)))
         (emit (and (< lane lanes) (unsigned-byte-p 24 record) (< 0 scale) (< scale 32768))))
    (implies (and (fq468-tied-metadata-reset-released k envs outs)
                  (fq468-tied-metadata-live-sample 3 k outs)
                  (unsigned-byte-p 6 group) (unsigned-byte-p 3 word-index)
                  (unsigned-byte-p 3 record-index) (unsigned-byte-p 7 lanes)
                  (unsigned-byte-p 256 word))
             (and (equal (fq468-tied-metadata-pin 'valid k outs) (if emit 1 0))
                  (implies emit
                           (and (equal (fq468-tied-metadata-pin 'exponent k outs) (loghead 8 record))
                                (equal (fq468-tied-metadata-pin 'multiplier k outs) scale)
                                (equal (fq468-tied-metadata-pin 'row k outs) (+ (* 64 group) lane))
                                (equal (fq468-tied-metadata-pin 'last k outs) (if (equal (+ 1 lane) lanes) 1 0)))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-tied-metadata-reader-emits-the-indexed-record-for-its-real-lane (base-cycle k)))
           :in-theory (e/d (fq468-tied-metadata-reset-released fq468-tied-metadata-live-sample
                            fq468-tied-metadata-pin fq468-tied-metadata-reader-fsm-output-map
                            fq468-outputs fq468-clock unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logtail
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-pinned-metadata-satisfies-the-real-lane-emit-guard
  (let* ((lane (+ (* 8 word-index) record-index))
         (lanes (if (equal group 62) 51 64))
         (word (nth (+ (* 8 group) word-index) *fq468-pinned-embedding-metadata-words*))
         (record (loghead 32 (logtail (* 32 record-index) word)))
         (scale (loghead 16 (logtail 8 record))))
    (implies (and (unsigned-byte-p 6 group) (< group 63)
                  (unsigned-byte-p 3 word-index) (unsigned-byte-p 3 record-index))
             (and (unsigned-byte-p 256 word)
                  (implies (< lane lanes)
                           (and (unsigned-byte-p 24 record) (< 0 scale) (< scale 32768))))))
  :hints (("Goal"
           :use (fq468-tied-metadata-group-lane-agrees-with-global-vocabulary-index
                 (:instance fq468-pinned-tied-metadata-indexed-record-is-legal-or-zero-padding
                   (word-index (+ (* 8 group) word-index))))
           :in-theory (e/d (fq468-tied-real-metadata-record-p unsigned-byte-p)
                           (nth loghead logtail logext))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-metadata-pinned-word-has-a-defined-capture-width
  (implies (and (unsigned-byte-p 6 group) (< group 63) (unsigned-byte-p 3 word-index)
                (equal word (nth (+ (* 8 group) word-index) *fq468-pinned-embedding-metadata-words*)))
           (unsigned-byte-p 256 word))
  :hints (("Goal"
           :use ((:instance fq468-pinned-metadata-satisfies-the-real-lane-emit-guard (record-index 0)))
           :in-theory (disable unsigned-byte-p nth loghead logtail)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-metadata-defined-capture-survives-to-the-lane-clock
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n (+ 2 k)))
         (word (fq468-tied-metadata-pin 'word-seen k outs)))
    (implies (and (fq468-tied-metadata-capture-clock k envs outs) (unsigned-byte-p 256 word)
                  (fq468-tied-metadata-emission-window n (+ 2 k) envs outs))
             (and (equal (fq468-tied-metadata-pin 'saved-seen end outs) word)
                  (unsigned-byte-p 256 (fq468-tied-metadata-pin 'saved-seen end outs)))))
  :hints (("Goal"
           :use (fq468-g50-tied-metadata-capture-clock-installs-its-response
                 (:instance fq468-g50-tied-metadata-emission-window-retains-the-accepted-word (k (+ 2 k))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-tied-metadata-pin unsigned-byte-p
                               fq468-tied-metadata-capture-clock fq468-tied-metadata-emission-window)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-latched-model-metadata-emits-its-record-for-the-actual-lane
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n (+ 2 k)))
         (group (fq468-tied-metadata-pin 'group-seen end outs))
         (word-index (fq468-tied-metadata-pin 'word-index-seen end outs))
         (record-index (fq468-tied-metadata-pin 'record-index-seen end outs))
         (lanes (if (equal group 62) 51 64))
         (lane (+ (* 8 word-index) record-index))
         (word (nth (+ (* 8 group) word-index) *fq468-pinned-embedding-metadata-words*))
         (record (loghead 32 (logtail (* 32 record-index) word))))
    (implies (and (fq468-tied-metadata-capture-clock k envs outs)
                  (equal (fq468-tied-metadata-pin 'word-seen k outs) word)
                  (fq468-tied-metadata-emission-window n (+ 2 k) envs outs)
                  (fq468-tied-metadata-reset-released end envs outs)
                  (fq468-tied-metadata-live-sample 3 end outs)
                  (unsigned-byte-p 6 group) (< group 63) (unsigned-byte-p 3 word-index) (unsigned-byte-p 3 record-index)
                  (equal (fq468-tied-metadata-pin 'lanes-seen end outs) lanes))
             (and (equal (fq468-tied-metadata-pin 'valid end outs) (if (< lane lanes) 1 0))
                  (implies (< lane lanes)
                           (and (equal (fq468-tied-metadata-pin 'exponent end outs) (loghead 8 record))
                                (equal (fq468-tied-metadata-pin 'multiplier end outs) (loghead 16 (logtail 8 record)))
                                (equal (fq468-tied-metadata-pin 'row end outs) (+ (* 64 group) lane))
                                (equal (fq468-tied-metadata-pin 'last end outs) (if (equal (+ 1 lane) lanes) 1 0)))))))
  :hints (("Goal"
           :use (fq468-tied-metadata-defined-capture-survives-to-the-lane-clock
                 (:instance fq468-tied-metadata-pinned-word-has-a-defined-capture-width
                   (word (fq468-tied-metadata-pin 'word-seen k (fq468-outputs envs initst)))
                   (group (fq468-tied-metadata-pin 'group-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst)))
                   (word-index (fq468-tied-metadata-pin 'word-index-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst))))
                 (:instance fq468-tied-metadata-live-sample-decodes-its-saved-word
                   (k (fq468-after-clocks n (+ 2 k))))
                 (:instance fq468-pinned-metadata-satisfies-the-real-lane-emit-guard
                   (group (fq468-tied-metadata-pin 'group-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst)))
                   (word-index (fq468-tied-metadata-pin 'word-index-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst)))
                   (record-index (fq468-tied-metadata-pin 'record-index-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst)))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-tied-metadata-pin
                               fq468-tied-metadata-capture-clock fq468-tied-metadata-emission-window
                               fq468-tied-metadata-reset-released fq468-tied-metadata-live-sample
                               unsigned-byte-p nth loghead logtail logext)
           :do-not-induct t))
  :rule-classes nil)
