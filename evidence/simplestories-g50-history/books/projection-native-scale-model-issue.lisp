(in-package "SV")

(include-book "projection-native-scale-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(local (defthm fq468-projection-postscale-and-metadata-observe-the-same-issue-and-row
  (let ((scale (fq468-g50-projection-native-postscale-view))
        (issue (fq468-projection-tile-issue-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'issue scale)) (cadr (hons-get 'issue-seen issue)))
         (equal (cadr (hons-get 'issue-row scale)) (cadr (hons-get 'ordinal-seen issue)))))
  :hints (("Goal" :in-theory (enable fq468-g50-projection-native-postscale-view
                                   fq468-projection-postscale-ports-fsm-output-map
                                   fq468-projection-tile-issue-edge-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-projection-scale-selected-tile-uses-the-registered-dot-and-metadata
  (let ((scale (fq468-g50-projection-selected-postscale-view tile)))
    (implies (unsigned-byte-p 2 tile)
             (equal (fq468-projection-scale-tile-data row (nth tile (fq468-g50-projection-native-scale-tiles)) k outs)
                    (list row
                          (logext 35 (fq468-projection-tile-pin 'dot-seen scale k outs))
                          (fq468-projection-tile-pin 'multiplier-seen scale k outs)
                          (logext 8 (fq468-projection-tile-pin 'exponent-seen scale k outs))))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (e/d (fq468-projection-scale-tile-data fq468-g50-projection-native-scale-tiles
                            fq468-g50-projection-native-scale-tile-view fq468-projection-tile-pin
                            unsigned-byte-p integer-range-p)
                           (fq468-g50-projection-selected-postscale-view lhs-eval-zx logext))))
  :rule-classes nil))

(local (fgl::def-fgl-thm fq468-projection-scale-decodes-a-signed-model-exponent
  (implies (signed-byte-p 8 exp)
           (equal (logext 8 (loghead 8 exp)) exp))
  :rule-classes nil))

(defthm fq468-g50-physical-issue-with-model-dot-and-metadata-supplies-the-scale-record
  (let* ((issue (fq468-projection-tile-issue-edge-fsm-output-map))
         (row (fq468-projection-tile-pin 'ordinal-seen issue k outs))
         (scale (fq468-g50-projection-selected-postscale-view (logtail 4 row)))
         (exp (+ input-exp (acl2::ssv-meta-exponent meta row) -15))
         (record (fq468-projection-scale-issued-data (fq468-g50-projection-native-postscale-view)
                                                     (fq468-g50-projection-native-scale-tiles) k outs)))
    (implies (and (equal (fq468-projection-tile-pin 'issue-seen issue k outs) 1)
                  (unsigned-byte-p 6 row) (signed-byte-p 8 exp)
                  (equal (logext 35 (fq468-projection-tile-pin 'dot-seen scale (+ 2 k) outs))
                         (acl2::ssv-dot xs stripes row))
                  (equal (cons (fq468-projection-tile-pin 'exponent-seen scale (+ 2 k) outs)
                               (fq468-projection-tile-pin 'multiplier-seen scale (+ 2 k) outs))
                         (cons (loghead 8 exp) (acl2::ssv-meta-multiplier meta row))))
             (fq468-projection-scale-model-input record xs stripes meta input-exp)))
  :hints (("Goal"
           :use (fq468-projection-postscale-and-metadata-observe-the-same-issue-and-row
                 (:instance fq468-projection-scale-selected-tile-uses-the-registered-dot-and-metadata
                            (row (fq468-projection-tile-pin 'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map) k outs))
                            (tile (logtail 4 (fq468-projection-tile-pin 'ordinal-seen
                                                                       (fq468-projection-tile-issue-edge-fsm-output-map) k outs)))
                            (k (+ 2 k)))
                 (:instance fq468-projection-scale-decodes-a-signed-model-exponent
                            (exp (+ input-exp
                                    (acl2::ssv-meta-exponent meta
                                      (fq468-projection-tile-pin 'ordinal-seen
                                        (fq468-projection-tile-issue-edge-fsm-output-map) k outs)) -15))))
           :in-theory (e/d (fq468-projection-scale-issued-data fq468-projection-scale-model-input fq468-projection-tile-pin)
                           (fq468-g50-projection-selected-postscale-view fq468-g50-projection-native-scale-tiles
                            fq468-g50-projection-native-postscale-view lhs-eval-zx nth
                            fq468-projection-scale-tile-data loghead logtail logext acl2::ssv-dot
                            acl2::ssv-meta-exponent acl2::ssv-meta-multiplier))
           :do-not-induct t))
  :rule-classes nil)
