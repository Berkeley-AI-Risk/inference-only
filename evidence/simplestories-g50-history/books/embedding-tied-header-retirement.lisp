(in-package "SV")

(include-book "embedding-tied-header-calendar"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-header-acceptance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-tied-header-count-and-transfer-are-the-storage-inputs
  (and (equal (fq468-tied-header-pin 'count-seen k outs) (fq468-tied-header-control-pin 'count-seen k outs))
       (equal (fq468-tied-header-pin 'take-row-seen k outs) (fq468-tied-header-control-pin 'take-row k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-tied-header-pin fq468-tied-header-control-pin
                                  fq468-tied-header-storage-fsm-output-map fq468-tied-header-control-fsm-output-map)
                                 (lhs-eval-zx nth))))))

(defund fq468-tied-header-reader-storage-clock (k envs outs)
  (and (fq468-tied-header-reader-clock k envs outs)
       (fq468-tied-header-storage-clock k envs outs)
       (fq468-tied-header-packed-arrays-defined k outs)))

(defun fq468-tied-header-following-metadata-clocks (n k envs outs)
  (and (fq468-tied-header-reader-storage-clock k envs outs)
       (or (zp n)
           (and (equal (fq468-tied-header-control-pin 'done-valid-seen k outs) 0)
                (fq468-tied-header-following-metadata-clocks (1- n) (+ 2 k) envs outs)))))

(local (defthm fq468-tied-header-following-clocks-qualify-the-reader-prefix
  (implies (fq468-tied-header-following-metadata-clocks n k envs outs)
           (fq468-tied-header-reader-prefix n k envs outs))
  :hints (("Goal" :induct (fq468-tied-header-following-metadata-clocks n k envs outs)
           :in-theory (enable fq468-tied-header-reader-prefix fq468-tied-header-following-metadata-clocks
                              fq468-tied-header-reader-storage-clock)))))

(local (defthm fq468-tied-header-following-clocks-qualify-the-completion-clock
  (implies (fq468-tied-header-following-metadata-clocks n k envs outs)
           (fq468-tied-header-reader-clock (fq468-after-clocks n k) envs outs))
  :hints (("Goal" :induct (fq468-tied-header-following-metadata-clocks n k envs outs)
           :in-theory (enable fq468-after-clocks fq468-tied-header-following-metadata-clocks
                              fq468-tied-header-reader-storage-clock)))))

(local (defthm fq468-tied-header-valid-write-uses-the-unwrapped-count
  (implies (and (unsigned-byte-p 6 lane) (natp count) (< lane count) (< count 64))
           (not (equal (loghead 6 count) lane)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p acl2::loghead-identity)))
  :rule-classes nil))

(local (defthm fq468-tied-header-a-later-metadata-clock-leaves-the-selected-lane-untouched
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tied-header-control-pin 'count-seen k outs)))
    (implies (and (fq468-tied-header-reader-state group k outs)
                  (fq468-tied-header-reader-storage-clock k envs outs)
                  (unsigned-byte-p 6 lane) (< lane count))
             (and (fq468-tied-header-row-hold-clock lane k envs outs)
                  (< lane (fq468-tied-header-control-pin 'count-seen (+ 2 k) outs))
                  (implies (equal (fq468-tied-header-control-pin 'done-valid-seen k outs) 0)
                           (fq468-tied-header-reader-state group (+ 2 k) outs)))))
  :hints (("Goal"
           :use (fq468-g50-tied-metadata-clock-advances-count-and-releases-the-complete-header
                 (:instance fq468-tied-header-valid-write-uses-the-unwrapped-count
                   (count (fq468-tied-header-control-pin 'count-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-tied-header-reader-storage-clock fq468-tied-header-reader-state
                            fq468-tied-header-reader-clock fq468-tied-header-row-hold-clock
                            fq468-tied-group-lanes unsigned-byte-p)
                           (fq468-outputs fq468-tied-header-storage-clock fq468-tied-header-packed-arrays-defined
                            fq468-tied-header-pin fq468-tied-header-control-pin fq468-tied-header-installed-state
                            fq468-tied-header-live-control-sample fq468-clock loghead))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-counter-prevents-later-writes-to-a-selected-lane
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tied-header-reader-state group k outs)
                  (fq468-tied-header-following-metadata-clocks n k envs outs)
                  (unsigned-byte-p 6 lane) (< lane (fq468-tied-header-control-pin 'count-seen k outs)))
             (fq468-tied-header-row-hold-window (+ 1 (nfix n)) lane k envs outs)))
  :hints (("Goal"
           :induct (fq468-tied-header-following-metadata-clocks n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-tied-header-following-metadata-clocks fq468-tied-header-row-hold-window)
                           (fq468-outputs fq468-tied-header-reader-state fq468-tied-header-reader-storage-clock
                            fq468-tied-header-control-pin fq468-tied-header-row-hold-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((fq468-tied-header-row-hold-window 1 lane k envs (fq468-outputs envs initst))
                    (fq468-tied-header-row-hold-window 0 lane (+ 2 k) envs (fq468-outputs envs initst)))
           :use fq468-tied-header-a-later-metadata-clock-leaves-the-selected-lane-untouched)
          ("Subgoal *1/2" :use fq468-tied-header-a-later-metadata-clock-leaves-the-selected-lane-untouched))
  :rule-classes nil)

(local (defthm fq468-tied-header-selected-write-advances-past-its-lane
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-tied-header-reader-state group k outs)
                  (fq468-tied-header-reader-clock k envs outs)
                  (fq468-tied-header-row-write-clock lane k envs outs))
             (and (fq468-tied-header-reader-state group (+ 2 k) outs)
                  (equal (fq468-tied-header-control-pin 'count-seen (+ 2 k) outs) (+ 1 lane)))))
  :hints (("Goal"
           :use fq468-g50-tied-metadata-clock-advances-count-and-releases-the-complete-header
           :in-theory (e/d (fq468-tied-header-reader-clock fq468-tied-header-reader-state
                            fq468-tied-header-row-write-clock unsigned-byte-p)
                           (fq468-outputs fq468-tied-header-control-pin fq468-tied-header-pin
                            fq468-tied-header-storage-clock fq468-tied-header-installed-state
                            fq468-tied-header-live-control-sample fq468-tied-group-lanes fq468-clock))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-header-next-clock-after-a-prefix
  (equal (+ 2 (fq468-after-clocks n k)) (fq468-after-clocks (+ 1 (nfix n)) k))
  :hints (("Goal" :induct (fq468-after-clocks n k)
           :in-theory (enable fq468-after-clocks))
          ("Subgoal *1/1" :expand ((fq468-after-clocks 1 k)
                                   (fq468-after-clocks 0 (+ 2 k)))))
  :rule-classes nil))

(defund fq468-tied-header-accept-sample (n k later)
  (+ 2 (fq468-after-clocks later (+ 2 (fq468-after-clocks n (+ 2 k))))))

(defund fq468-tied-header-retirement-window (token n k later envs outs)
  (let* ((group (logtail 6 token))
         (lane (loghead 6 token))
         (emit (fq468-after-clocks n (+ 2 k)))
         (first (+ 2 emit))
         (done (fq468-after-clocks later first))
         (accept (fq468-tied-header-accept-sample n k later)))
    (and (fq468-tied-header-row-write-clock lane emit envs outs)
         (fq468-tied-header-reader-state group emit outs)
         (fq468-tied-header-reader-clock emit envs outs)
         (fq468-tied-header-following-metadata-clocks later first envs outs)
         (equal (+ 1 lane (fq468-tied-header-offered-rows later first outs)) (fq468-tied-group-lanes group))
         (equal (fq468-tied-header-control-pin 'done-valid-seen done outs) 1)
         (fq468-tied-header-live-control-sample accept outs)
         (fq468-clock (fq468-tied-header-control-fsm-constraints) accept envs outs)
         (fq468-tied-header-consumer-clock token accept envs outs))))

(local (defthm fq468-tied-header-model-fields-are-integers
  (and (integerp (car (fq468-tied-header-model-fields token)))
       (integerp (cdr (fq468-tied-header-model-fields token))))
  :hints (("Goal" :in-theory (enable fq468-tied-header-model-fields)))
  :rule-classes nil))

(defthm fq468-g50-counted-metadata-supplies-the-selected-header-at-completion
  (let* ((outs (fq468-outputs envs initst))
         (lane (loghead 6 token))
         (done (fq468-after-clocks later (+ 2 (fq468-after-clocks n (+ 2 k)))))
         (accept (fq468-tied-header-accept-sample n k later))
         (fields (fq468-tied-header-model-fields token)))
    (implies (and (fq468-tied-metadata-token-emission token n k envs outs)
                  (fq468-tied-header-retirement-window token n k later envs outs))
             (and (equal (fq468-tied-header-control-pin 'take-done done outs) 1)
                  (equal (fq468-tied-header-control-pin 'header-valid accept outs) 1)
                  (equal (fq468-tied-header-pair lane accept outs) fields)
                  (equal (fq468-tied-header-consumer-pin 'header-ready-seen accept outs) 1)
                  (equal (fq468-tied-header-consumer-pin 'next-phase (+ 2 accept) outs) 3)
                  (equal (fq468-tied-header-consumer-pin 'next-column (+ 2 accept) outs) 0)
                  (equal (fq468-tied-header-consumer-pin 'next-exponent (+ 2 accept) outs) (car fields))
                  (equal (fq468-tied-header-consumer-pin 'next-multiplier (+ 2 accept) outs) (cdr fields)))))
  :hints (("Goal"
           :use (fq468-g50-accepted-pinned-metadata-row-populates-its-token-lane
                 fq468-tied-header-model-fields-are-integers
                 (:instance fq468-g50-tied-header-row-survives-qualified-hold-clocks
                   (n (+ 1 (nfix later))) (lane (loghead 6 token))
                   (k (+ 2 (fq468-after-clocks n (+ 2 k)))))
                 (:instance fq468-tied-header-selected-write-advances-past-its-lane
                   (group (logtail 6 token)) (lane (loghead 6 token)) (k (fq468-after-clocks n (+ 2 k))))
                 (:instance fq468-tied-header-following-clocks-qualify-the-reader-prefix
                   (n later) (k (+ 2 (fq468-after-clocks n (+ 2 k)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-tied-header-following-clocks-qualify-the-completion-clock
                   (n later) (k (+ 2 (fq468-after-clocks n (+ 2 k)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-tied-metadata-counter-prevents-later-writes-to-a-selected-lane
                   (group (logtail 6 token)) (lane (loghead 6 token))
                   (n later) (k (+ 2 (fq468-after-clocks n (+ 2 k)))))
                 (:instance fq468-tied-header-next-clock-after-a-prefix
                   (n later) (k (+ 2 (fq468-after-clocks n (+ 2 k)))))
                 (:instance fq468-g50-tied-metadata-complete-prefix-and-done-offer-the-installed-header
                   (group (logtail 6 token)) (n later) (k (+ 2 (fq468-after-clocks n (+ 2 k)))))
                 (:instance fq468-g50-pinned-metadata-capture-and-retention-supply-the-accepted-embedding-header
                   (hold (+ 1 (nfix later)))))
           :in-theory (e/d (fq468-tied-header-retirement-window fq468-tied-header-accept-sample
                            fq468-tied-header-row-write-clock)
                           (fq468-outputs fq468-after-clocks fq468-tied-header-reader-state fq468-tied-header-reader-clock
                            fq468-tied-header-following-metadata-clocks fq468-tied-header-reader-prefix
                            fq468-tied-header-offered-rows fq468-tied-header-row-hold-window
                            fq468-tied-header-control-pin fq468-tied-header-pin fq468-tied-header-storage-clock
                            fq468-tied-header-consumer-pin fq468-tied-header-consumer-clock fq468-tied-header-model-fields
                            fq468-tied-header-pair
                            fq468-tied-header-live-control-sample fq468-tied-header-control-fsm-constraints
                            fq468-tied-metadata-token-emission fq468-tied-group-lanes fq468-clock loghead logtail nth))
           :do-not-induct t))
  :rule-classes nil)
