(in-package "SV")

(include-book "projection-materialized-model-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-header-accepted-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-header-tile-metadata-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-issued-metadata-witness-p
    (n k base issued returned group lanes header-ages tile-ages tile-k issue input-exp envs outs image)
  (let* ((owner-map (fq468-datapath-ddr-edge-fsm-output-map))
         (reader-map (fq468-projection-metadata-reader-edge-fsm-output-map))
         (validate (fq468-projection-header-validation-ports-fsm-output-map))
         (header-map (fq468-projection-metadata-header-edge-fsm-output-map))
         (emit (fq468-after-clocks n k))
         (lane (fq468-projection-metadata-emitted-lane reader-map emit outs))
         (tile (logtail 4 lane))
         (row (loghead 4 lane))
         (tile-map (fq468-g50-projection-metadata-tile-view tile))
         (issue-map (fq468-projection-tile-issue-edge-fsm-output-map))
         (header (fq468-projection-header-row lane header-map tile-k outs))
         (stream-lanes (fq468-frame-buffer-pin header-map 'stream-lanes tile-k outs))
         (act (fq468-frame-buffer-pin header-map 'engine-act-exp tile-k outs)))
     (and (equal issue (fq468-after-clocks tile-ages tile-k))
          (natp n) (natp k) (posp header-ages) (posp tile-ages) (natp tile-k) (unsigned-byte-p 6 lane)
          (fq468-projection-model-region-invariant base issued returned owner-map k outs)
          (fq468-projection-metadata-word-invariant base returned reader-map k outs image)
          (fq468-projection-metadata-window n k base issued returned group lanes reader-map owner-map outs image)
          (fq468-projection-metadata-reader-clock group lanes reader-map owner-map emit outs)
          (fq468-projection-metadata-emits-p reader-map emit outs)
          (qpw-wordsp image) (<= (+ base 8) (len image))
          (fq468-g50-projection-header-checked-emission-clock emit envs outs)
          (equal (fq468-frame-buffer-pin validate 'fault-seen (+ 2 emit) outs) 0)
          (equal (fq468-frame-buffer-pin validate 'group-seen emit outs) group)
          (fq468-g50-projection-header-store-window header-ages lane emit envs outs)
          (equal (fq468-frame-buffer-latest-clock :write nil lane header-ages emit header-map outs) emit)
          (equal (fq468-after-clocks header-ages emit) tile-k)
          (unsigned-byte-p 7 stream-lanes) (< lane stream-lanes)
          (equal (fq468-frame-buffer-pin header-map 'header-valid tile-k outs) 1)
          (fq468-clock (fq468-projection-metadata-header-edge-fsm-constraints) tile-k envs outs)
          (equal (fq468-frame-buffer-pin header-map 'engine-meta-fire tile-k outs) 1)
          (equal (fq468-frame-buffer-pin header-map 'engine-meta-error tile-k outs) 0)
          (equal (fq468-frame-buffer-pin header-map 'engine-meta-count tile-k outs) lane)
          (equal (fq468-frame-buffer-pin header-map 'parent-lane tile-k outs) lane)
          (unsigned-byte-p 8 act) (equal (logext 8 act) input-exp)
          (fq468-g50-projection-tile-store-window tile-ages tile row tile-k envs outs)
          (equal (fq468-frame-buffer-latest-clock :write nil row tile-ages tile-k tile-map outs) tile-k)
          (signed-byte-p 8 (fq468-projection-metadata-source-power input-exp header))
          (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) issue envs outs)
          (equal (fq468-projection-tile-pin 'issue-seen issue-map issue outs) 1)
          (equal (fq468-projection-tile-pin 'ordinal-seen issue-map issue outs) lane))))

(defthm fq468-g50-accepted-image-metadata-reaches-its-issued-scale-row
  (let* ((outs (fq468-outputs envs initst))
         (emit (fq468-after-clocks n k))
         (lane (fq468-projection-metadata-emitted-lane (fq468-projection-metadata-reader-edge-fsm-output-map) emit outs))
         (scale-map (fq468-g50-projection-selected-postscale-view (logtail 4 lane)))
         (issue (fq468-after-clocks tile-ages tile-k))
         (meta (acl2::ssv-region image base 8)))
    (implies
     (fq468-projection-issued-metadata-witness-p
      n k base issued returned group lanes header-ages tile-ages tile-k issue input-exp envs outs image)
     (equal (cons (fq468-projection-tile-pin 'exponent-seen scale-map (+ 2 issue) outs)
                  (fq468-projection-tile-pin 'multiplier-seen scale-map (+ 2 issue) outs))
            (cons (loghead 8 (+ input-exp (acl2::ssv-meta-exponent meta lane) -15))
                  (acl2::ssv-meta-multiplier meta lane)))))
  :hints (("Goal"
           :use (fq468-g50-projection-first-writes-materialize-the-issued-model-metadata
                 (:instance fq468-g50-accepted-metadata-emission-writes-its-addressed-header-row
                            (k (fq468-after-clocks n k))
                            (owner-map (fq468-datapath-ddr-edge-fsm-output-map)))
                 (:instance fq468-g50-first-header-metadata-write-establishes-the-physical-bank-window
                            (n header-ages) (k (fq468-after-clocks n k))
                            (row (fq468-projection-metadata-emitted-lane
                                  (fq468-projection-metadata-reader-edge-fsm-output-map)
                                  (fq468-after-clocks n k) (fq468-outputs envs initst))))
                 (:instance fq468-g50-projection-header-publishes-the-addressed-known-row
                            (k tile-k)
                            (row (fq468-projection-metadata-emitted-lane
                                  (fq468-projection-metadata-reader-edge-fsm-output-map)
                                  (fq468-after-clocks n k) (fq468-outputs envs initst))))
                 (:instance fq468-g50-accepted-engine-metadata-stores-its-ordinal-tile-row
                            (k tile-k)
                            (lane (fq468-projection-metadata-emitted-lane
                                   (fq468-projection-metadata-reader-edge-fsm-output-map)
                                   (fq468-after-clocks n k) (fq468-outputs envs initst))))
                 (:instance fq468-g50-projection-selected-header-lane-supplies-the-tile-write-data
                            (k tile-k)
                            (tile (logtail 4 (fq468-projection-metadata-emitted-lane
                                              (fq468-projection-metadata-reader-edge-fsm-output-map)
                                              (fq468-after-clocks n k) (fq468-outputs envs initst))))
                            (lane (fq468-projection-metadata-emitted-lane
                                   (fq468-projection-metadata-reader-edge-fsm-output-map)
                                   (fq468-after-clocks n k) (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-issued-metadata-witness-p fq468-projection-metadata-known-pair-p)
                           (fq468-outputs fq468-after-clocks fq468-clock fq468-frame-buffer-pin
                            fq468-projection-tile-pin fq468-frame-buffer-transfers fq468-frame-buffer-latest-clock
                            fq468-projection-metadata-emitted-lane fq468-g50-projection-header-checked-emission-clock
                            fq468-projection-model-region-invariant fq468-projection-metadata-word-invariant
                            fq468-projection-metadata-window fq468-projection-metadata-reader-clock
                            fq468-projection-metadata-emits-p fq468-projection-header-row
                            fq468-projection-metadata-bank-row fq468-projection-metadata-bank-window
                            fq468-projection-metadata-write-data fq468-projection-metadata-source-power
                            fq468-g50-projection-header-store-window fq468-g50-projection-tile-store-window
                            fq468-g50-projection-metadata-tile-view fq468-g50-projection-metadata-tile-constraints
                            fq468-g50-projection-selected-postscale-view acl2::ssv-region acl2::ssv-meta-exponent
                            acl2::ssv-meta-multiplier qpw-wordsp loghead logtail logext))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
