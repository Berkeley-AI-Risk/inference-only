(in-package "SV")

(include-book "projection-accepted-model-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-scale-model-issue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthm fq468-g50-image-metadata-witness-identifies-the-physical-issue
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-tile-issue-edge-fsm-output-map))
         (row (fq468-projection-tile-pin 'ordinal-seen map issue outs))
         (tile (fq468-g50-projection-selected-postscale-view (logtail 4 row)))
         (meta (acl2::ssv-region image base 8)))
    (implies (fq468-projection-issued-metadata-witness-p
              n k base issued returned group lanes header-ages tile-ages tile-k issue input-exp envs outs image)
             (and (equal (fq468-projection-tile-pin 'issue-seen map issue outs) 1)
                  (unsigned-byte-p 6 row)
                  (equal (cons (fq468-projection-tile-pin 'exponent-seen tile (+ 2 issue) outs)
                               (fq468-projection-tile-pin 'multiplier-seen tile (+ 2 issue) outs))
                         (cons (loghead 8 (+ input-exp (acl2::ssv-meta-exponent meta row) -15))
                               (acl2::ssv-meta-multiplier meta row))))))
  :hints (("Goal"
           :use fq468-g50-accepted-image-metadata-reaches-its-issued-scale-row
           :in-theory (e/d (fq468-projection-issued-metadata-witness-p)
                           (fq468-outputs fq468-after-clocks fq468-clock fq468-projection-tile-pin fq468-frame-buffer-pin
                            fq468-projection-metadata-emitted-lane fq468-projection-metadata-reader-clock
                            fq468-projection-model-region-invariant fq468-projection-metadata-word-invariant
                            fq468-projection-metadata-window fq468-projection-metadata-emits-p qpw-wordsp
                            fq468-g50-projection-header-checked-emission-clock fq468-g50-projection-header-store-window
                            fq468-g50-projection-tile-store-window fq468-frame-buffer-latest-clock
                            fq468-projection-header-row fq468-projection-metadata-source-power
                            fq468-g50-projection-metadata-tile-constraints fq468-g50-projection-selected-postscale-view
                            loghead logtail logext acl2::ssv-region acl2::ssv-meta-exponent acl2::ssv-meta-multiplier))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-image-metadata-and-modeled-dot-supply-the-issued-scale-record
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-projection-tile-issue-edge-fsm-output-map))
         (row (fq468-projection-tile-pin 'ordinal-seen map issue outs))
         (tile (fq468-g50-projection-selected-postscale-view (logtail 4 row)))
         (meta (acl2::ssv-region image base 8))
         (record (fq468-projection-scale-issued-data (fq468-g50-projection-native-postscale-view)
                                                     (fq468-g50-projection-native-scale-tiles) issue outs)))
    (implies (and (fq468-projection-issued-metadata-witness-p
                   n k base issued returned group lanes header-ages tile-ages tile-k issue input-exp envs outs image)
                  (signed-byte-p 8 (+ input-exp (acl2::ssv-meta-exponent meta row) -15))
                  (equal (logext 35 (fq468-projection-tile-pin 'dot-seen tile (+ 2 issue) outs))
                         (acl2::ssv-dot xs stripes row)))
             (fq468-projection-scale-model-input record xs stripes meta input-exp)))
  :hints (("Goal"
           :use (fq468-g50-image-metadata-witness-identifies-the-physical-issue
                 (:instance fq468-g50-physical-issue-with-model-dot-and-metadata-supplies-the-scale-record
                            (k issue) (meta (acl2::ssv-region image base 8)) (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-projection-issued-metadata-witness-p
                               fq468-projection-scale-model-input fq468-projection-scale-issued-data
                               fq468-g50-projection-native-postscale-view fq468-g50-projection-native-scale-tiles
                               fq468-g50-projection-selected-postscale-view fq468-projection-tile-pin
                               logtail loghead logext acl2::ssv-dot acl2::ssv-region acl2::ssv-meta-exponent
                               acl2::ssv-meta-multiplier)
           :do-not-induct t))
  :rule-classes nil)
