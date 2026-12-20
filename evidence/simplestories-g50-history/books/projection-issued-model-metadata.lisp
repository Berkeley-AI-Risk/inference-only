(in-package "SV")

(include-book "projection-issued-postscale" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm fq468-g50-ordered-projection-image-supplies-the-issued-scale-metadata
  (let* ((outs (fq468-outputs envs initst))
         (owner-map (fq468-datapath-ddr-edge-fsm-output-map))
         (reader-map (fq468-projection-metadata-reader-edge-fsm-output-map))
         (header-map (fq468-projection-metadata-header-edge-fsm-output-map))
         (emit (fq468-after-clocks n k))
         (lane (fq468-projection-metadata-emitted-lane reader-map emit outs))
         (tile (logtail 4 lane))
         (row (loghead 4 lane))
         (tile-map (fq468-g50-projection-metadata-tile-view tile))
         (issue-map (fq468-projection-tile-issue-edge-fsm-output-map))
         (scale-map (fq468-g50-projection-selected-postscale-view tile))
         (issue (fq468-after-clocks tile-ages tile-k))
         (header-clock (fq468-after-clocks header-ages header-k))
         (header (fq468-projection-header-row lane header-map header-clock outs))
         (meta (acl2::ssv-region image base 8)))
    (implies
     (and (natp n) (natp k) (natp header-ages) (natp header-k) (natp tile-ages) (natp tile-k)
          (integerp input-exp) (unsigned-byte-p 6 lane)
          (fq468-projection-model-region-invariant base issued returned owner-map k outs)
          (fq468-projection-metadata-word-invariant base returned reader-map k outs image)
          (fq468-projection-metadata-window n k base issued returned group lanes reader-map owner-map outs image)
          (fq468-projection-metadata-reader-clock group lanes reader-map owner-map emit outs)
          (fq468-projection-metadata-emits-p reader-map emit outs)
          (qpw-wordsp image) (<= (+ base 8) (len image))
          (equal (fq468-projection-metadata-write-data header-map emit outs)
                 (cons (fq468-frame-buffer-pin reader-map 'metadata-exponent emit outs)
                       (fq468-frame-buffer-pin reader-map 'metadata-multiplier emit outs)))
          (fq468-projection-metadata-bank-window header-ages 64 lane header-map header-k outs)
          (equal (fq468-frame-buffer-latest-clock :write nil lane header-ages header-k header-map outs) emit)
          (equal header (fq468-projection-metadata-bank-row 64 lane header-map header-clock outs))
          (fq468-projection-metadata-bank-window tile-ages 16 row tile-map tile-k outs)
          (equal (fq468-frame-buffer-latest-clock :write nil row tile-ages tile-k tile-map outs) tile-write)
          tile-write
          (equal (fq468-projection-metadata-write-data tile-map tile-write outs)
                 (cons (loghead 8 (fq468-projection-metadata-source-power input-exp header)) (cdr header)))
          (signed-byte-p 8 (fq468-projection-metadata-source-power input-exp header))
          (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) issue envs outs)
          (equal (fq468-projection-tile-pin 'issue-seen issue-map issue outs) 1)
          (equal (fq468-projection-tile-pin 'ordinal-seen issue-map issue outs) lane))
     (equal (cons (fq468-projection-tile-pin 'exponent-seen scale-map (+ 2 issue) outs)
                  (fq468-projection-tile-pin 'multiplier-seen scale-map (+ 2 issue) outs))
            (cons (loghead 8 (+ input-exp (acl2::ssv-meta-exponent meta lane) -15))
                  (acl2::ssv-meta-multiplier meta lane)))))
  :hints (("Goal"
           :use (fq468-g50-ordered-projection-image-supplies-the-registered-row-metadata
                 (:instance fq468-g50-projection-issued-ordinal-supplies-the-metadata-read-row
                            (k (fq468-after-clocks tile-ages tile-k))
                            (outs (fq468-outputs envs initst))
                            (tile (logtail 4 (fq468-projection-metadata-emitted-lane
                                              (fq468-projection-metadata-reader-edge-fsm-output-map)
                                              (fq468-after-clocks n k) (fq468-outputs envs initst)))))
                 (:instance fq468-g50-postscale-metadata-inputs-use-the-tile-result-flops
                            (tile (logtail 4 (fq468-projection-metadata-emitted-lane
                                              (fq468-projection-metadata-reader-edge-fsm-output-map)
                                              (fq468-after-clocks n k) (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-projection-tile-pin fq468-g50-projection-tile-metadata-result)
                           (fq468-outputs fq468-after-clocks fq468-clock lhs-eval-zx nth
                            fq468-frame-buffer-pin fq468-projection-metadata-emitted-lane
                            fq468-g50-projection-metadata-tile-view fq468-g50-projection-metadata-tile-constraints
                            fq468-g50-projection-selected-postscale-view fq468-projection-tile-issue-edge-fsm-output-map
                            fq468-projection-model-region-invariant fq468-projection-metadata-word-invariant
                            fq468-projection-metadata-reader-clock fq468-projection-metadata-window
                            fq468-projection-metadata-bank-window fq468-projection-metadata-write-data
                            fq468-projection-metadata-emits-p fq468-frame-buffer-latest-clock
                            fq468-projection-metadata-bank-row fq468-projection-header-row
                            fq468-projection-metadata-source-power acl2::ssv-region acl2::ssv-meta-exponent
                            acl2::ssv-meta-multiplier qpw-wordsp loghead logtail))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
