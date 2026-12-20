(in-package "SV")

(include-book "head-model-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-result-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))

; The projection proof observes signed group-local records. The selector
; sees the global row ID and the original unsigned physical bit patterns.
(defund fq468-head-encode-projection-result (group record)
  (list (+ (* 64 group) (car record))
        (loghead 50 (cadr record))
        (loghead 8 (caddr record))))

(defun fq468-head-encode-projection-results (group records)
  (if (endp records)
      nil
    (cons (fq468-head-encode-projection-result group (car records))
          (fq468-head-encode-projection-results group (cdr records)))))

(local
 (defun fq468-head-value-offset-induct (rank lane)
   (if (zp rank) lane
     (fq468-head-value-offset-induct (1- rank) (+ 1 lane)))))

(local
 (defthm fq468-head-existing-model-group-record-is-the-scaled-dot
   (let ((lane (+ start rank)))
     (implies (and (natp start) (natp rank) (< lane 64))
              (and (equal (nth rank (acl2::ssv-group-values xs stripes meta start))
                          (fq468-head-model-score lane xs stripes meta))
                   (equal (nth rank (acl2::ssv-group-exponents input-exp meta start))
                          (fq468-head-model-source-exp lane input-exp meta)))))
   :hints (("Goal" :induct (fq468-head-value-offset-induct rank start)
            :in-theory (e/d (acl2::ssv-group-values acl2::ssv-group-exponents
                             fq468-head-model-score fq468-head-model-source-exp)
                            (acl2::ssv-dot acl2::ssv-meta-multiplier acl2::ssv-meta-exponent))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/1" :expand ((acl2::ssv-group-values xs stripes meta start)
                                    (acl2::ssv-group-exponents input-exp meta start))))
   :rule-classes nil))

(local
 (defthm fq468-head-encoded-projection-record-uses-the-head-reference
   (implies (and (natp lane) (< lane 64))
            (equal (fq468-head-encode-projection-result
                    group (fq468-projection-model-row-record lane xs stripes meta input-exp))
                   (fq468-head-model-logit group lane xs input-exp stripes meta)))
   :hints (("Goal" :use ((:instance fq468-head-existing-model-group-record-is-the-scaled-dot
                                    (rank lane) (start 0)))
            :in-theory (e/d (fq468-head-encode-projection-result fq468-projection-model-row-record
                             fq468-head-model-logit)
                            (acl2::ssv-group-values acl2::ssv-group-exponents
                             fq468-head-model-score fq468-head-model-source-exp loghead nth))
            :do-not-induct t))))

(local
 (defthm fq468-head-length-of-encoded-projection-records
   (equal (len (fq468-head-encode-projection-results group records)) (len records))))

(local
 (defthm fq468-head-projection-model-records-preserve-the-number-of-rows
   (equal (len (fq468-projection-model-row-records rows xs stripes meta input-exp))
          (len rows))))

(local
 (defthm fq468-head-projection-emit-prefix-has-its-row-count
   (equal (len (fq468-projection-emit-row-prefix count)) (nfix count))))

(local
 (defthm fq468-head-projection-emit-prefix-has-its-ordered-row
   (implies (and (natp lane) (natp count) (< lane count))
            (equal (nth lane (fq468-projection-emit-row-prefix count)) lane))
   :hints (("Goal" :induct (fq468-projection-emit-row-prefix count)))))

(local
 (defthm fq468-head-encoded-projection-reference-uses-the-indexed-row
   (implies (and (natp lane) (< lane (len rows)))
            (equal (nth lane (fq468-head-encode-projection-results group
                              (fq468-projection-model-row-records rows xs stripes meta input-exp)))
                   (fq468-head-encode-projection-result
                    group (fq468-projection-model-row-record (nth lane rows) xs stripes meta input-exp))))
   :hints (("Goal" :induct (nth lane rows)
            :in-theory (disable fq468-projection-model-row-record fq468-head-encode-projection-result)))))

(defthm fq468-head-encoded-projection-group-is-the-head-reference
  (implies (and (natp group) (< group 63))
           (equal (fq468-head-encode-projection-results
                    group (fq468-projection-model-row-records
                           (fq468-projection-emit-row-prefix (fq468-fixed-projection-lanes 7 group))
                           xs
                           (fq468-head-model-weight-stripes group image)
                           (fq468-head-model-group-metadata group image) input-exp))
                  (fq468-head-model-group group xs input-exp image)))
  :hints (("Goal" :in-theory (e/d (fq468-fixed-projection-lanes fq468-fixed-projection-groups)
                                  (fq468-head-encode-projection-results fq468-head-model-group
                                   fq468-projection-model-row-records fq468-projection-emit-row-prefix
                                   (:e fq468-projection-emit-row-prefix) nth)))
          (and stable-under-simplificationp (acl2::equal-by-nths-hint)))
  :rule-classes nil)

(defund fq468-head-group-result-window (n k group xs input-exp image engine tiles wrapper outs)
  (let ((lanes (fq468-fixed-projection-lanes 7 group)))
    (and (natp k) (posp n) (natp group) (< group 63)
         (equal (len xs) 256) (fq468-projection-a16-list-p xs)
         (equal (fq468-projection-emit-count engine k outs) 0)
         (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
         (fq468-projection-scale-window n k engine tiles outs)
         (fq468-projection-scale-retirement-window n k engine outs)
         (fq468-projection-emit-window n k lanes engine outs)
         (fq468-projection-scale-model-window n k engine tiles xs
                                             (fq468-head-model-weight-stripes group image)
                                             (fq468-head-model-group-metadata group image) input-exp outs)
         (fq468-projection-wrapper-result-window n k engine wrapper outs)
         (equal (fq468-projection-engine-phase engine (+ k (* 2 n)) outs) 5))))

(defthm fq468-head-completed-group-returns-the-reference-logits
  (implies (fq468-head-group-result-window n k group xs input-exp image engine tiles wrapper outs)
           (equal (fq468-head-encode-projection-results
                    group (fq468-projection-wrapper-observed-results n k engine wrapper outs))
                  (fq468-head-model-group group xs input-exp image)))
  :hints (("Goal"
           :use (fq468-head-encoded-projection-group-is-the-head-reference
                 (:instance fq468-projection-wrapper-receives-the-complete-reference-group-at-done
                            (lanes (fq468-fixed-projection-lanes 7 group))
                            (stripes (fq468-head-model-weight-stripes group image))
                            (meta (fq468-head-model-group-metadata group image))))
           :in-theory (e/d (fq468-head-group-result-window fq468-fixed-projection-lanes
                            fq468-fixed-projection-groups)
                            (fq468-head-model-group fq468-head-encode-projection-results
                             fq468-projection-model-row-records fq468-projection-emit-row-prefix
                             fq468-projection-wrapper-observed-results fq468-projection-wrapper-result-window
                             fq468-projection-scale-window fq468-projection-scale-retirement-window
                             fq468-projection-emit-window fq468-projection-scale-model-window))
           :do-not-induct t))
  :rule-classes nil)

; Each pair records the quiet clocks before the group followed by the
; completion window. All groups are sampled on one uninterrupted OUTS
; history, and a quiet interval cannot retire an intervening wrapper row.
(defun fq468-head-completed-group-cuts (cuts group k xs input-exp image engine tiles wrapper outs)
  (if (endp cuts)
      (and (equal cuts nil) (equal group 63))
    (let* ((gap (caar cuts))
           (clocks (cadar cuts))
           (start (+ k (* 2 gap))))
      (and (natp group) (< group 63) (natp k) (natp gap)
           (not (fq468-projection-wrapper-observed-results gap k engine wrapper outs))
           (fq468-head-group-result-window clocks start group xs input-exp image engine tiles wrapper outs)
           (fq468-head-completed-group-cuts (cdr cuts) (+ 1 group) (+ start (* 2 clocks))
                                           xs input-exp image engine tiles wrapper outs)))))

(defun fq468-head-observed-group-cuts (cuts group k engine wrapper outs)
  (if (endp cuts)
      nil
    (let* ((gap (caar cuts))
           (clocks (cadar cuts))
           (start (+ k (* 2 gap))))
      (append (fq468-head-encode-projection-results
               group (fq468-projection-wrapper-observed-results clocks start engine wrapper outs))
              (fq468-head-observed-group-cuts (cdr cuts) (+ 1 group) (+ start (* 2 clocks))
                                             engine wrapper outs)))))

(defthm fq468-head-completed-cut-history-retires-the-ordered-reference-groups
  (implies (fq468-head-completed-group-cuts cuts group k xs input-exp image engine tiles wrapper outs)
           (equal (fq468-head-observed-group-cuts cuts group k engine wrapper outs)
                  (fq468-head-model-groups group xs input-exp image)))
  :hints (("Goal"
           :induct (fq468-head-completed-group-cuts cuts group k xs input-exp image engine tiles wrapper outs)
           :in-theory (disable fq468-head-group-result-window fq468-head-encode-projection-results
                               fq468-projection-wrapper-observed-results fq468-head-model-group)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/3"
           :use ((:instance fq468-head-completed-group-returns-the-reference-logits
                            (n (cadar cuts)) (k (+ k (* 2 (caar cuts))))))
           :expand ((fq468-head-model-groups group xs input-exp image))))
  :rule-classes nil)

(defthm fq468-head-job7-qualified-group-retirements-carry-all-4019-logits
  (implies (fq468-head-completed-group-cuts cuts 0 k xs input-exp image engine tiles wrapper outs)
           (let ((results (fq468-head-observed-group-cuts cuts 0 k engine wrapper outs)))
             (and (equal results (fq468-head-model-logits xs input-exp image))
                  (equal (len results) 4019))))
  :hints (("Goal"
           :use (fq468-head-model-has-exactly-4019-rows
                 (:instance fq468-head-completed-cut-history-retires-the-ordered-reference-groups
                            (group 0)))
           :in-theory (e/d (fq468-head-model-logits)
                            (fq468-head-model-groups fq468-head-model-has-exactly-4019-rows
                             fq468-head-observed-group-cuts fq468-head-completed-group-cuts))
           :do-not-induct t))
  :rule-classes nil)
