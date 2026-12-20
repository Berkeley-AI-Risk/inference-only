(in-package "SV")

(include-book "embedding-tied-header-storage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-metadata-reader-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-packed-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tied-header-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-tied-header-storage-fsm-output-map))) (nth k outs)))

(defund fq468-tied-header-pair (lane k outs)
  (cons (fq468-tied-header-cell 8 lane (fq468-tied-header-pin 'exponent-ram-seen k outs))
        (fq468-tied-header-cell 16 lane (fq468-tied-header-pin 'multiplier-ram-seen k outs))))

(defund fq468-tied-header-token-record (token)
  (loghead 32 (logtail (* 32 (loghead 3 token))
                      (nth (logtail 3 token) *fq468-pinned-embedding-metadata-words*))))

(defund fq468-tied-header-model-fields (token)
  (let ((record (fq468-tied-header-token-record token)))
    (cons (loghead 8 record) (loghead 16 (logtail 8 record)))))

(defund fq468-tied-header-storage-clock (k envs outs)
  (and (fq468-clock (fq468-tied-header-storage-fsm-constraints) k envs outs)
       (equal (fq468-tied-header-pin 'reset-seen k outs) 1)
       (equal (fq468-tied-header-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (fq468-tied-header-pin 'rise-count-seen (+ 1 k) outs)
              (fq468-tied-header-pin 'count-seen k outs))
       (equal (fq468-tied-header-pin 'rise-take-row-seen (+ 1 k) outs)
              (fq468-tied-header-pin 'take-row-seen k outs))))

(defund fq468-tied-header-row-write-clock (lane k envs outs)
  (and (fq468-tied-header-storage-clock k envs outs)
       (unsigned-byte-p 6 lane)
       (equal (fq468-tied-header-pin 'count-seen k outs) lane)
       (equal (fq468-tied-header-pin 'take-row-seen k outs) 1)
       (equal (fq468-tied-header-pin 'rise-exponent-seen (+ 1 k) outs)
              (fq468-tied-header-pin 'exponent-seen k outs))
       (equal (fq468-tied-header-pin 'rise-multiplier-seen (+ 1 k) outs)
              (fq468-tied-header-pin 'multiplier-seen k outs))))

(defund fq468-tied-header-packed-arrays-defined (k outs)
  (and (unsigned-4vec-p 512 (fq468-tied-header-pin 'exponent-ram-seen k outs))
       (unsigned-4vec-p 1024 (fq468-tied-header-pin 'multiplier-ram-seen k outs))))

(defund fq468-tied-header-row-hold-clock (lane k envs outs)
  (let ((count (fq468-tied-header-pin 'count-seen k outs))
        (write (fq468-tied-header-pin 'take-row-seen k outs)))
    (and (fq468-tied-header-storage-clock k envs outs)
         (unsigned-byte-p 6 lane) (unsigned-byte-p 7 count) (unsigned-byte-p 1 write)
         (or (equal write 0) (not (equal lane (loghead 6 count))))
         (fq468-tied-header-packed-arrays-defined k outs))))

(defun fq468-tied-header-row-hold-window (n lane k envs outs)
  (if (zp n)
      t
    (and (fq468-tied-header-row-hold-clock lane k envs outs)
         (fq468-tied-header-row-hold-window (1- n) lane (+ 2 k) envs outs))))

(local (defthm fq468-tied-header-clock-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-tied-header-write-clock-installs-the-row
  (let* ((outs (fq468-outputs envs initst))
         (exponent (fq468-tied-header-pin 'exponent-seen k outs))
         (multiplier (fq468-tied-header-pin 'multiplier-seen k outs)))
    (implies (and (fq468-tied-header-row-write-clock lane k envs outs)
                  (unsigned-byte-p 8 exponent) (unsigned-byte-p 16 multiplier))
             (equal (fq468-tied-header-pair lane (+ 2 k) outs) (cons exponent multiplier))))
  :hints (("Goal"
           :use (fq468-tied-header-clock-indices
                 (:instance fq468-g50-accepted-metadata-row-writes-its-exponent-and-multiplier-cells
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-tied-header-row-write-clock fq468-tied-header-storage-clock
                            fq468-tied-header-pair fq468-tied-header-cell fq468-tied-header-pin fq468-outputs
                            fq468-clock fq468-tied-header-storage-fsm-output-map unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take 4vec-part-select
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-header-hold-clock-keeps-the-row
  (let* ((outs (fq468-outputs envs initst))
         (pair (fq468-tied-header-pair lane k outs)))
    (implies (and (fq468-tied-header-row-hold-clock lane k envs outs)
                  (integerp (car pair)) (integerp (cdr pair)))
             (equal (fq468-tied-header-pair lane (+ 2 k) outs) pair)))
  :hints (("Goal"
           :use (fq468-tied-header-clock-indices
                 (:instance fq468-g50-metadata-row-write-preserves-other-defined-header-cells
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                   (exp-hi (4vec->upper (fq468-tied-header-pin 'exponent-ram-seen k (fq468-outputs envs initst))))
                   (exp-lo (4vec->lower (fq468-tied-header-pin 'exponent-ram-seen k (fq468-outputs envs initst))))
                   (mul-hi (4vec->upper (fq468-tied-header-pin 'multiplier-ram-seen k (fq468-outputs envs initst))))
                   (mul-lo (4vec->lower (fq468-tied-header-pin 'multiplier-ram-seen k (fq468-outputs envs initst)))))
                 (:instance 4vec-elim
                   (x (fq468-tied-header-pin 'exponent-ram-seen k (fq468-outputs envs initst))))
                 (:instance 4vec-elim
                   (x (fq468-tied-header-pin 'multiplier-ram-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-tied-header-row-hold-clock fq468-tied-header-storage-clock
                            fq468-tied-header-packed-arrays-defined fq468-tied-header-pair fq468-tied-header-cell
                            fq468-tied-header-pin fq468-outputs fq468-clock
                            fq468-tied-header-storage-fsm-output-map unsigned-4vec-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take 4vec-part-select
                            loghead 4vec 4vec-equal 4vec->upper 4vec->lower unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tied-header-row-survives-qualified-hold-clocks
  (let* ((outs (fq468-outputs envs initst))
         (pair (fq468-tied-header-pair lane k outs)))
    (implies (and (fq468-tied-header-row-hold-window n lane k envs outs)
                  (integerp (car pair)) (integerp (cdr pair)))
             (equal (fq468-tied-header-pair lane (fq468-after-clocks n k) outs) pair)))
  :hints (("Goal"
           :induct (fq468-tied-header-row-hold-window n lane k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-tied-header-row-hold-window fq468-after-clocks)
                           (fq468-outputs fq468-tied-header-pair fq468-tied-header-row-hold-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-tied-header-hold-clock-keeps-the-row :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-tied-header-write-fields-are-the-child-outputs
  (and (equal (fq468-tied-header-pin 'exponent-seen k outs) (fq468-tied-metadata-pin 'exponent k outs))
       (equal (fq468-tied-header-pin 'multiplier-seen k outs) (fq468-tied-metadata-pin 'multiplier k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-tied-header-pin fq468-tied-metadata-pin fq468-tied-header-storage-fsm-output-map
                            fq468-tied-metadata-reader-fsm-output-map)
                           (lhs-eval-zx nth))))))

(defund fq468-tied-metadata-token-emission-schedule (token n k envs outs)
  (let* ((emit (fq468-after-clocks n (+ 2 k)))
         (group (logtail 6 token))
         (lane (loghead 6 token)))
    (and (unsigned-byte-p 12 token) (< token 4019)
         (fq468-tied-metadata-emission-window n (+ 2 k) envs outs)
         (fq468-tied-metadata-reset-released emit envs outs)
         (fq468-tied-metadata-live-sample 3 emit outs)
         (equal (fq468-tied-metadata-pin 'group-seen emit outs) group)
         (equal (fq468-tied-metadata-pin 'word-index-seen emit outs) (logtail 3 lane))
         (equal (fq468-tied-metadata-pin 'record-index-seen emit outs) (loghead 3 lane))
         (equal (fq468-tied-metadata-pin 'lanes-seen emit outs) (if (equal group 62) 51 64)))))

(defund fq468-tied-metadata-token-emission (token n k envs outs)
  (and (fq468-tied-metadata-token-emission-schedule token n k envs outs)
       (fq468-tied-metadata-capture-clock k envs outs)
       (equal (fq468-tied-metadata-pin 'word-seen k outs)
              (nth (logtail 3 token) *fq468-pinned-embedding-metadata-words*))))

; Rewriting the concrete 504-word metadata image exceeds the default stack limit.
(set-rewrite-stack-limit 4000)

(defthm fq468-g50-accepted-pinned-metadata-row-populates-its-token-lane
  (let* ((outs (fq468-outputs envs initst))
         (emit (fq468-after-clocks n (+ 2 k)))
         (lane (loghead 6 token)))
    (implies (and (fq468-tied-metadata-token-emission token n k envs outs)
                  (fq468-tied-header-row-write-clock lane emit envs outs))
             (equal (fq468-tied-header-pair lane (+ 2 emit) outs) (fq468-tied-header-model-fields token))))
  :hints (("Goal"
           :use (fq468-pinned-tied-metadata-record-for-the-selected-token-lane
                 qpi-every-legal-token-selects-one-of-the-63-groups
                 fq468-g50-latched-model-metadata-emits-its-record-for-the-actual-lane
                 (:instance fq468-tied-header-write-clock-installs-the-row
                   (lane (loghead 6 token)) (k (fq468-after-clocks n (+ 2 k))))
                 (:instance qpw-low-tail-reconstruction (width 3) (pos (loghead 6 token))))
           :in-theory (e/d (fq468-tied-metadata-token-emission fq468-tied-header-model-fields
                            fq468-tied-metadata-token-emission-schedule
                            fq468-tied-header-token-record)
                           (fq468-outputs fq468-after-clocks fq468-tied-header-row-write-clock fq468-tied-header-pair
                            fq468-tied-metadata-live-sample fq468-tied-metadata-emission-window fq468-tied-metadata-capture-clock
                            fq468-tied-metadata-reset-released fq468-tied-header-pin fq468-tied-metadata-pin
                            fq468-tied-real-metadata-record-p qpw-low-tail-reconstruction nth loghead logtail))
           :do-not-induct t))
  :rule-classes nil)
