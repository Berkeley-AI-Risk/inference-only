(in-package "SV")

(include-book "projection-accepted-model-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-authenticated-metadata-witness-establishes-the-model-exponent-range
  (let* ((outs (fq468-outputs envs initst))
         (row (fq468-projection-tile-pin 'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map) issue outs))
         (meta (acl2::ssv-region image base 8)))
    (implies (fq468-projection-issued-metadata-witness-p
              n k base issued returned group lanes header-ages tile-ages tile-k issue input-exp envs outs image)
             (signed-byte-p 8 (+ input-exp (acl2::ssv-meta-exponent meta row) -15))))
  :hints (("Goal"
           :use ((:instance fq468-projection-accepted-metadata-is-the-fixed-row-multiplier-and-exponent
                            (map (fq468-projection-metadata-reader-edge-fsm-output-map))
                            (owner-map (fq468-datapath-ddr-edge-fsm-output-map))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-accepted-metadata-emission-writes-its-addressed-header-row
                            (k (fq468-after-clocks n k))
                            (owner-map (fq468-datapath-ddr-edge-fsm-output-map)))
                 (:instance fq468-g50-first-header-metadata-write-establishes-the-physical-bank-window
                            (n header-ages) (k (fq468-after-clocks n k))
                            (row (fq468-projection-metadata-emitted-lane
                                  (fq468-projection-metadata-reader-edge-fsm-output-map)
                                  (fq468-after-clocks n k) (fq468-outputs envs initst))))
                 (:instance fq468-projection-metadata-row-keeps-its-last-physical-write
                            (n header-ages) (k (fq468-after-clocks n k)) (rows 64)
                            (map (fq468-projection-metadata-header-edge-fsm-output-map))
                            (lane (fq468-projection-metadata-emitted-lane
                                   (fq468-projection-metadata-reader-edge-fsm-output-map)
                                   (fq468-after-clocks n k) (fq468-outputs envs initst)))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-header-publishes-the-addressed-known-row
                            (k tile-k)
                            (row (fq468-projection-metadata-emitted-lane
                                  (fq468-projection-metadata-reader-edge-fsm-output-map)
                                  (fq468-after-clocks n k) (fq468-outputs envs initst))))
                 (:instance fq468-g50-projection-header-write-data-is-the-reader-output
                            (k (fq468-after-clocks n k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-issued-metadata-witness-p
                            fq468-projection-metadata-source-power fq468-projection-metadata-emitted-lane)
                           (fq468-outputs fq468-after-clocks fq468-clock fq468-projection-tile-pin fq468-frame-buffer-pin
                            fq468-frame-buffer-transfers fq468-frame-buffer-latest-clock
                            fq468-projection-model-region-invariant fq468-projection-metadata-word-invariant
                            fq468-projection-metadata-window fq468-projection-metadata-reader-clock
                            fq468-projection-metadata-emits-p fq468-g50-projection-header-checked-emission-clock
                            fq468-g50-projection-header-store-window fq468-g50-projection-tile-store-window
                            fq468-projection-metadata-bank-window fq468-projection-metadata-bank-row
                            fq468-projection-metadata-write-data fq468-projection-metadata-known-pair-p
                            fq468-projection-header-row fq468-g50-projection-metadata-tile-constraints
                            qpw-wordsp loghead logtail logext signed-byte-p
                            acl2::ssv-region acl2::ssv-meta-exponent acl2::ssv-meta-multiplier))
           :do-not-induct t))
  :rule-classes nil)
