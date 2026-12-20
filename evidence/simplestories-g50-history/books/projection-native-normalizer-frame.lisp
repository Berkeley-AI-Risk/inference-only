(in-package "SV")

(include-book "projection-frame-group-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-qkv-normalizer-frame-labels" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-frame-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

; The authenticated retirement theorems supply the group-relative records.
; The physical cursor and quiet-gap proofs supply the job-wide framing.
(defund fq468-projection-native-frame-group-window (group k base total xs input-exp envs outs)
  (let* ((gap (first group))
         (clocks (second group))
         (lanes (third group))
         (emit (+ k (* 2 gap)))
         (engine (fq468-g50-projection-native-postscale-view))
         (normalizer (fq468-projection-native-normalizer-view)))
    (and (natp k) (natp gap) (posp clocks) (posp lanes) (<= lanes 64)
         (natp base) (posp total) (<= (+ base lanes) total)
         (fq468-projection-native-normalizer-gap-window gap k envs outs)
         (fq468-projection-native-normalizer-window clocks emit envs outs)
         (fq468-group-before-retirement-window clocks emit envs outs)
         (fq468-projection-native-normalizer-total-window clocks emit total outs)
         (equal (fq468-group-retirement-pin 'row-seen emit outs) base)
         (equal (fq468-projection-normalizer-observed-rows clocks emit engine normalizer outs)
                (fq468-projection-model-row-records
                 (fq468-projection-emit-row-prefix lanes) xs (fourth group) (fifth group) input-exp)))))

(defun fq468-projection-native-frame-window (groups k base total xs input-exp envs outs)
  (if (endp groups)
      (equal base total)
    (let ((group (car groups)))
      (and (fq468-projection-native-frame-group-window group k base total xs input-exp envs outs)
           (fq468-projection-native-frame-window
            (cdr groups) (+ k (* 2 (fq468-projection-frame-group-clocks group)))
            (+ base (third group)) total xs input-exp envs outs)))))

(local (defthm fq468-native-frame-clock-count-is-natural
  (natp (fq468-projection-frame-clocks groups))
  :hints (("Goal" :in-theory (enable fq468-projection-frame-group-clocks)))
  :rule-classes :type-prescription))

(local (defthm fq468-native-frame-group-keeps-its-model-record-count
  (let* ((raw (fq468-projection-model-row-records rows xs stripes meta input-exp))
         (labeled (fq468-projection-label-job-rows raw base total)))
    (equal (len labeled) (len rows)))
  :hints (("Goal" :induct (len rows)))))

(local (defthm fq468-native-frame-row-prefix-has-its-lane-count
  (equal (len (fq468-projection-emit-row-prefix count)) (nfix count))))

(local (defthm fq468-native-frame-group-model-has-one-record-per-lane
  (implies (natp (third group))
           (equal (len (fq468-projection-frame-model-group group base total xs input-exp))
                  (third group)))
  :hints (("Goal" :in-theory (enable fq468-projection-frame-model-group)))))

(local (defthm fq468-g50-native-frame-segment-has-its-absolute-model-records
  (let* ((outs (fq468-outputs envs initst))
         (normalizer (fq468-projection-native-normalizer-view)))
    (implies (fq468-projection-native-frame-group-window group k base total xs input-exp envs outs)
             (equal (fq468-projection-normalizer-job-rows (fq468-projection-frame-group-clocks group)
                                                         k normalizer outs)
                    (fq468-projection-frame-model-group group base total xs input-exp))))
  :hints (("Goal"
           :use ((:instance fq468-g50-native-normalizer-gap-has-no-accepted-job-rows (n (first group)))
                 (:instance fq468-projection-normalizer-job-rows-split-at-a-sample
                   (before (first group)) (after (second group))
                   (normalizer (fq468-projection-native-normalizer-view)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-qualified-model-group-has-absolute-normalizer-job-records
                   (k (+ k (* 2 (first group)))) (n (second group)) (count (third group))
                   (stripes (fourth group)) (meta (fifth group))))
           :in-theory (e/d (fq468-projection-native-frame-group-window fq468-projection-frame-group-clocks
                            fq468-projection-frame-model-group)
                           (fq468-outputs fq468-projection-normalizer-job-rows-split-at-a-sample
                            fq468-projection-native-normalizer-gap-window fq468-projection-native-normalizer-window
                            fq468-group-before-retirement-window fq468-projection-native-normalizer-total-window
                            fq468-group-retirement-pin fq468-projection-normalizer-observed-rows
                            fq468-projection-label-job-rows fq468-projection-model-row-records
                            fq468-projection-emit-row-prefix fq468-projection-normalizer-job-rows
                            fq468-projection-native-normalizer-view fq468-g50-projection-native-postscale-view))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-native-normalizer-assembles-the-complete-model-frame
  (let* ((outs (fq468-outputs envs initst))
         (normalizer (fq468-projection-native-normalizer-view))
         (records (fq468-projection-normalizer-job-rows (fq468-projection-frame-clocks groups) k normalizer outs)))
    (implies (and (natp base) (natp k)
                  (fq468-projection-native-frame-window groups k base total xs input-exp envs outs))
             (and (equal records (fq468-projection-frame-model-rows groups base total xs input-exp))
                  (equal (+ base (len records)) total))))
  :hints (("Goal"
           :induct (fq468-projection-native-frame-window groups k base total xs input-exp envs
                                                        (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-normalizer-job-rows-split-at-a-sample
                               fq468-projection-frame-model-group fq468-projection-native-normalizer-view)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-normalizer-job-rows-split-at-a-sample
                   (before (fq468-projection-frame-group-clocks (car groups)))
                   (after (fq468-projection-frame-clocks (cdr groups)))
                   (normalizer (fq468-projection-native-normalizer-view)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-native-frame-segment-has-its-absolute-model-records (group (car groups))))
           :in-theory (e/d (fq468-projection-native-frame-group-window fq468-projection-frame-group-clocks)
                           (fq468-outputs fq468-projection-normalizer-job-rows-split-at-a-sample
                            fq468-projection-normalizer-job-rows fq468-projection-frame-model-group
                            fq468-projection-native-normalizer-gap-window fq468-projection-native-normalizer-window
                            fq468-group-before-retirement-window fq468-projection-native-normalizer-total-window
                            fq468-group-retirement-pin fq468-projection-normalizer-observed-rows
                            fq468-projection-model-row-records fq468-projection-emit-row-prefix
                            fq468-projection-native-normalizer-view fq468-g50-projection-native-postscale-view))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-normalizer-assembles-the-fixed-qkv-frame
  (let* ((outs (fq468-outputs envs initst))
         (normalizer (fq468-projection-native-normalizer-view))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (records (fq468-projection-normalizer-job-rows (fq468-projection-frame-clocks groups) k normalizer outs)))
    (implies (and (natp k) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs))
             (and (equal records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
                  (equal (len records) total))))
  :hints (("Goal"
           :use ((:instance fq468-g50-native-normalizer-assembles-the-complete-model-frame
                   (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
                   (base 0) (total (if (equal job 0) 256 128))))
           :in-theory (disable fq468-outputs fq468-qkv-native-frame-groups fq468-projection-frame-model-rows
                               fq468-projection-native-frame-window fq468-projection-frame-clocks
                               fq468-projection-normalizer-job-rows fq468-projection-native-normalizer-view)
           :do-not-induct t))
  :rule-classes nil)
