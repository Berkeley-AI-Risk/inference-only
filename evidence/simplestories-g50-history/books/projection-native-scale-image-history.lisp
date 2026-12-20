(in-package "SV")

(include-book "projection-native-scale-ranked-issue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The calendar carries reader and storage clock indices. Operand words and
; metadata values are obtained from the guarded trace and image.
(defund fq468-projection-native-image-issue-p
    (age k terminal lanes metadata-start base group input-exp witness xs stripes envs outs image)
  (let ((issue (+ k (* 2 age))))
    (and (fq468-projection-native-ranked-dot-issue-p age k terminal lanes envs outs)
         (fq468-projection-parent-operand-window age k (fq468-g50-head-ranked-parent-view) xs stripes outs)
         (fq468-projection-issued-metadata-witness-p
          (cdr (assoc-eq :reader-age witness)) metadata-start base
          (cdr (assoc-eq :issued witness)) (cdr (assoc-eq :returned witness)) group lanes
          (cdr (assoc-eq :header-ages witness)) (cdr (assoc-eq :tile-ages witness))
          (cdr (assoc-eq :tile-clock witness)) issue input-exp envs outs image))))

(defun fq468-projection-native-image-issue-window
    (n k terminal lanes metadata-start base group input-exp calendar xs stripes envs outs image)
  (if (zp n)
      t
    (let* ((age (+ terminal 19 (1- n)))
           (issue (+ k (* 2 age)))
           (map (fq468-projection-tile-issue-edge-fsm-output-map))
           (row (fq468-projection-tile-pin 'ordinal-seen map issue outs)))
      (and (fq468-projection-native-image-issue-window
            (1- n) k terminal lanes metadata-start base group input-exp calendar xs stripes envs outs image)
           (implies (equal (fq468-projection-tile-pin 'issue-seen map issue outs) 1)
                    (fq468-projection-native-image-issue-p
                     age k terminal lanes metadata-start base group input-exp
                     (nth row calendar) xs stripes envs outs image))))))

(local (defthm fq468-projection-scale-issued-record-has-a-physical-issue
  (implies (fq468-projection-scale-issued-data (fq468-g50-projection-native-postscale-view)
                                              (fq468-g50-projection-native-scale-tiles) k outs)
           (equal (fq468-projection-tile-pin 'issue-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                             k outs)
                  1))
  :hints (("Goal" :in-theory (e/d (fq468-projection-scale-issued-data fq468-projection-tile-pin
                                   fq468-g50-projection-native-postscale-view
                                   fq468-projection-postscale-ports-fsm-output-map
                                   fq468-projection-tile-issue-edge-fsm-output-map)
                                  (lhs-eval-zx nth loghead logtail fq468-projection-scale-tile-data))))
  :rule-classes nil))

(local (defthm fq468-projection-image-issue-clock-supplies-the-model-record
  (let* ((outs (fq468-outputs envs initst))
         (clock (+ k (* 2 age)))
         (meta (acl2::ssv-region image base 8)))
    (implies (and (fq468-projection-native-image-issue-p
                   age k terminal lanes metadata-start base group input-exp witness xs stripes envs outs image)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs))
             (fq468-projection-scale-model-input
              (fq468-projection-scale-issued-data (fq468-g50-projection-native-postscale-view)
                                                   (fq468-g50-projection-native-scale-tiles) clock outs)
              xs stripes meta input-exp)))
  :hints (("Goal"
           :use ((:instance fq468-g50-ranked-dot-and-authenticated-metadata-compose-at-the-physical-scale-issue
                            (n age) (metadata-age (cdr (assoc-eq :reader-age witness)))
                            (issued (cdr (assoc-eq :issued witness))) (returned (cdr (assoc-eq :returned witness)))
                            (header-ages (cdr (assoc-eq :header-ages witness)))
                            (tile-ages (cdr (assoc-eq :tile-ages witness)))
                            (tile-k (cdr (assoc-eq :tile-clock witness)))))
           :in-theory (e/d (fq468-projection-native-image-issue-p)
                           (fq468-outputs fq468-projection-native-ranked-dot-issue-p fq468-projection-issued-metadata-witness-p
                            fq468-projection-scale-model-input fq468-projection-scale-issued-data
                            fq468-projection-parent-operand-window fq468-projection-a16-list-p
                            fq468-projection-tile-pin acl2::ssv-region acl2::ssv-meta-exponent))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-modeled-scale-window-appends-one-clock
  (implies (posp n)
           (equal (fq468-projection-scale-model-window n emit engine tiles xs stripes meta input-exp outs)
                  (let* ((clock (+ emit (* 2 (1- n))))
                         (record (fq468-projection-scale-issued-data engine tiles clock outs)))
                    (and (fq468-projection-scale-model-window (1- n) emit engine tiles xs stripes meta input-exp outs)
                         (implies (and (fq468-projection-scale-advance engine clock outs)
                                       (not (fq468-projection-scale-flush engine clock outs)) record)
                                  (fq468-projection-scale-model-input record xs stripes meta input-exp))))))
  :hints (("Goal" :expand ((fq468-projection-scale-model-window n emit engine tiles xs stripes meta input-exp outs))))
  :rule-classes nil))

(defthm fq468-g50-native-ranked-and-authenticated-issues-supply-the-scale-model-window
  (let* ((outs (fq468-outputs envs initst))
         (emit (+ k (* 2 (+ terminal 19)))))
    (implies (and (fq468-projection-native-image-issue-window
                   n k terminal lanes metadata-start base group input-exp calendar xs stripes envs outs image)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs))
             (fq468-projection-scale-model-window n emit (fq468-g50-projection-native-postscale-view)
                                                  (fq468-g50-projection-native-scale-tiles)
                                                  xs stripes (acl2::ssv-region image base 8) input-exp outs)))
  :hints (("Goal"
           :induct (fq468-projection-native-image-issue-window
                    n k terminal lanes metadata-start base group input-exp calendar xs stripes envs
                    (fq468-outputs envs initst) image)
           :in-theory (disable fq468-outputs fq468-projection-native-image-issue-p acl2::ssv-region
                               fq468-projection-scale-model-input fq468-projection-scale-issued-data fq468-projection-tile-pin))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-image-issue-clock-supplies-the-model-record
                            (age (+ terminal 19 (1- n)))
                            (witness (nth (fq468-projection-tile-pin
                                           'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                           (+ k (* 2 (+ terminal 19 (1- n)))) (fq468-outputs envs initst))
                                          calendar)))
                 (:instance fq468-projection-scale-issued-record-has-a-physical-issue
                            (k (+ k (* 2 (+ terminal 19 (1- n))))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-modeled-scale-window-appends-one-clock
                            (emit (+ k (* 2 (+ terminal 19)))) (engine (fq468-g50-projection-native-postscale-view))
                            (tiles (fq468-g50-projection-native-scale-tiles)) (meta (acl2::ssv-region image base 8))
                            (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-projection-scale-model-window)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-ranked-and-authenticated-issues-retire-the-modeled-group
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (tiles (fq468-g50-projection-native-scale-tiles))
         (emit (+ k (* 2 (+ terminal 19))))
         (meta (acl2::ssv-region image base 8)))
    (implies (and (natp emit) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count view emit outs) 0)
                  (equal (fq468-projection-scale-captured-stages view tiles emit outs) '(nil nil nil nil))
                  (fq468-projection-native-scale-window n emit lanes envs outs)
                  (fq468-projection-native-emit-output-window n emit lanes envs outs)
                  (fq468-projection-native-image-issue-window
                   n k terminal lanes metadata-start base group input-exp calendar xs stripes envs outs image)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs)
                  (equal (fq468-projection-engine-phase view (+ emit (* 2 n)) outs) 5))
             (equal (fq468-projection-scale-observed-results n emit view outs)
                    (fq468-projection-model-row-records (fq468-projection-emit-row-prefix lanes)
                                                       xs stripes meta input-exp))))
  :hints (("Goal"
           :use (fq468-g50-native-ranked-and-authenticated-issues-supply-the-scale-model-window
                 (:instance fq468-g50-native-scale-done-publishes-the-complete-modeled-group
                            (k (+ k (* 2 (+ terminal 19)))) (meta (acl2::ssv-region image base 8))))
           :in-theory (disable fq468-outputs fq468-projection-emit-count fq468-projection-scale-captured-stages
                               fq468-projection-native-scale-window fq468-projection-native-emit-output-window
                               fq468-projection-native-image-issue-window fq468-projection-scale-model-window
                               fq468-projection-a16-list-p fq468-projection-engine-phase acl2::ssv-region
                               fq468-projection-scale-observed-results fq468-projection-model-row-records
                               fq468-projection-emit-row-prefix)
           :do-not-induct t))
  :rule-classes nil)
