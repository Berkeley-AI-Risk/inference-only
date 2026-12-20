(in-package "SV")

(include-book "projection-tile-issued-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-postscale-selected-tile-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-g50-projection-selected-postscale-view (tile)
  (case tile
    (0 (fq468-postscale-tile-0-ports-fsm-output-map))
    (1 (fq468-postscale-tile-1-ports-fsm-output-map))
    (2 (fq468-postscale-tile-2-ports-fsm-output-map))
    (3 (fq468-postscale-tile-3-ports-fsm-output-map))
    (otherwise nil)))

(defthm fq468-g50-postscale-metadata-inputs-use-the-tile-result-flops
  (let ((scale (fq468-g50-projection-selected-postscale-view tile))
        (metadata (fq468-g50-projection-metadata-tile-view tile)))
    (implies (unsigned-byte-p 2 tile)
             (and (equal (cadr (hons-get 'exponent-seen scale))
                         (cadr (hons-get 'result-exponent metadata)))
                  (equal (cadr (hons-get 'multiplier-seen scale))
                         (cadr (hons-get 'result-multiplier metadata))))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (enable fq468-g50-projection-selected-postscale-view
                              fq468-g50-projection-metadata-tile-view unsigned-byte-p integer-range-p)))
  :rule-classes nil)

(defthm fq468-g50-projection-issued-row-supplies-the-postscale-metadata-inputs
  (let* ((outs (fq468-outputs envs initst))
         (issue (fq468-projection-tile-issue-edge-fsm-output-map))
         (ordinal (fq468-projection-tile-pin 'ordinal-seen issue k outs))
         (tile (logtail 4 ordinal))
         (row (loghead 4 ordinal))
         (metadata (fq468-g50-projection-metadata-tile-view tile))
         (scale (fq468-g50-projection-selected-postscale-view tile))
         (fields (fq468-projection-metadata-bank-row 16 row metadata k outs)))
    (implies (and (unsigned-byte-p 6 ordinal)
                  (equal (fq468-projection-tile-pin 'issue-seen issue k outs) 1)
                  (integerp (car fields)) (integerp (cdr fields))
                  (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) k envs outs))
             (equal (cons (fq468-projection-tile-pin 'exponent-seen scale (+ 2 k) outs)
                          (fq468-projection-tile-pin 'multiplier-seen scale (+ 2 k) outs))
                    fields)))
  :hints (("Goal"
           :use (fq468-g50-projection-issue-registers-the-selected-metadata
                 (:instance fq468-g50-postscale-metadata-inputs-use-the-tile-result-flops
                            (tile (logtail 4 (fq468-projection-tile-pin
                                              'ordinal-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                              k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-projection-tile-pin fq468-g50-projection-tile-metadata-result)
                           (fq468-outputs fq468-clock lhs-eval-zx loghead logtail nth
                            fq468-g50-projection-metadata-tile-view fq468-projection-tile-issue-edge-fsm-output-map
                            fq468-g50-projection-selected-postscale-view fq468-g50-projection-metadata-tile-constraints
                            fq468-projection-metadata-bank-row))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
