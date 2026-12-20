(in-package "SV")

(include-book "projection-native-metadata-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-issue-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-projection-issue-and-metadata-read-share-physical-pins
  (let ((issue (fq468-projection-tile-issue-edge-fsm-output-map))
        (metadata (fq468-g50-projection-metadata-tile-view tile)))
    (implies (unsigned-byte-p 2 tile)
             (and (equal (cadr (hons-get 'read-seen metadata))
                         (cadr (hons-get 'issue-seen issue)))
                  (equal (cadr (hons-get 'read-row-seen metadata))
                         (lhs-concat 4 (cadr (hons-get 'ordinal-seen issue)) nil)))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (enable fq468-projection-tile-issue-edge-fsm-output-map
                              fq468-g50-projection-metadata-tile-view unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-known-ordinal-low-four-bits
  (implies (integerp ordinal)
           (equal (4vec-concat 4 ordinal 0) (loghead 4 ordinal)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower logapp)))))

(defthm fq468-g50-projection-issued-ordinal-supplies-the-metadata-read-row
  (let* ((issue (fq468-projection-tile-issue-edge-fsm-output-map))
         (metadata (fq468-g50-projection-metadata-tile-view tile))
         (ordinal (fq468-projection-tile-pin 'ordinal-seen issue k outs)))
    (implies (and (unsigned-byte-p 2 tile) (integerp ordinal))
             (and (equal (fq468-projection-tile-pin 'read-seen metadata k outs)
                         (fq468-projection-tile-pin 'issue-seen issue k outs))
                  (equal (fq468-projection-tile-pin 'read-row-seen metadata k outs)
                         (loghead 4 ordinal)))))
  :hints (("Goal"
           :use fq468-projection-issue-and-metadata-read-share-physical-pins
           :in-theory (e/d (fq468-projection-tile-pin lhs-concat-correct-zero)
                           (fq468-g50-projection-metadata-tile-view
                            fq468-projection-tile-issue-edge-fsm-output-map
                            lhs-eval-zx lhs-eval-zx-of-cons lhs-concat (:executable-counterpart lhs-concat)
                            4vec-concat loghead))))
  :rule-classes nil)

(defthm fq468-g50-projection-issue-registers-the-selected-metadata
  (let* ((outs (fq468-outputs envs initst))
         (issue (fq468-projection-tile-issue-edge-fsm-output-map))
         (ordinal (fq468-projection-tile-pin 'ordinal-seen issue k outs))
         (tile (logtail 4 ordinal))
         (row (loghead 4 ordinal))
         (metadata (fq468-g50-projection-metadata-tile-view tile))
         (fields (fq468-projection-metadata-bank-row 16 row metadata k outs)))
    (implies (and (unsigned-byte-p 6 ordinal)
                  (equal (fq468-projection-tile-pin 'issue-seen issue k outs) 1)
                  (integerp (car fields)) (integerp (cdr fields))
                  (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) k envs outs))
             (equal (fq468-g50-projection-tile-metadata-result tile (+ 2 k) outs) fields)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-issued-ordinal-supplies-the-metadata-read-row
                            (outs (fq468-outputs envs initst))
                            (tile (logtail 4 (fq468-projection-tile-pin
                                              'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                              k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-projection-tile-registered-metadata-comes-from-its-addressed-row
                            (tile (logtail 4 (fq468-projection-tile-pin
                                              'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                              k (fq468-outputs envs initst))))
                            (row (loghead 4 (fq468-projection-tile-pin
                                             'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                             k (fq468-outputs envs initst))))))
           :in-theory (disable fq468-projection-tile-pin fq468-outputs fq468-clock
                               fq468-g50-projection-metadata-tile-view fq468-projection-tile-issue-edge-fsm-output-map
                               fq468-g50-projection-metadata-tile-constraints fq468-g50-projection-tile-metadata-result
                               fq468-projection-metadata-bank-row loghead logtail)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
