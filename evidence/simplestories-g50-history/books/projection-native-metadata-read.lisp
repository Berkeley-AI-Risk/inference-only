(in-package "SV")

(include-book "projection-metadata-tile-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-g50-projection-metadata-tile-view (tile)
  (case tile
    (0 (fq468-g50-tile-0-metadata-ports-fsm-output-map))
    (1 (fq468-g50-tile-1-metadata-ports-fsm-output-map))
    (2 (fq468-g50-tile-2-metadata-ports-fsm-output-map))
    (3 (fq468-g50-tile-3-metadata-ports-fsm-output-map))
    (otherwise nil)))

(defund fq468-g50-projection-metadata-tile-constraints (tile)
  (case tile
    (0 (fq468-g50-tile-0-metadata-ports-fsm-constraints))
    (1 (fq468-g50-tile-1-metadata-ports-fsm-constraints))
    (2 (fq468-g50-tile-2-metadata-ports-fsm-constraints))
    (3 (fq468-g50-tile-3-metadata-ports-fsm-constraints))
    (otherwise nil)))

(defund fq468-g50-projection-tile-metadata-result (tile k outs)
  (let ((map (fq468-g50-projection-metadata-tile-view tile)))
    (cons (fq468-projection-tile-pin 'result-exponent map k outs)
          (fq468-projection-tile-pin 'result-multiplier map k outs))))

(local
 (defthm fq468-projection-tile-metadata-bank-rails-have-the-native-widths
   (let* ((map (fq468-g50-projection-metadata-tile-view tile))
          (exponents (fq468-projection-tile-pin 'exponent-bank map k outs))
          (multipliers (fq468-projection-tile-pin 'multiplier-bank map k outs)))
     (implies (unsigned-byte-p 2 tile)
              (and (unsigned-byte-p 128 (4vec->upper exponents))
                   (unsigned-byte-p 128 (4vec->lower exponents))
                   (unsigned-byte-p 256 (4vec->upper multipliers))
                   (unsigned-byte-p 256 (4vec->lower multipliers)))))
   :hints (("Goal"
            :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
            :in-theory (enable fq468-g50-projection-metadata-tile-view fq468-projection-tile-pin
                               lhs-eval-zx 4vec-concat 4vec-zero-ext unsigned-byte-p integer-range-p)))
   :rule-classes nil))

(local
 (defthm fq468-projection-tile-metadata-sample-rebuilds-from-its-rails
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal"
            :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defmacro fq468-prove-projection-native-metadata-read (tile)
  (let* ((prefix (concatenate 'string "FQ468-G50-TILE-" (str::natstr tile) "-METADATA-"))
         (native (intern-in-package-of-symbol
                  (concatenate 'string prefix "READ-SUPPLIES-THE-RESULT-ROW") 'fq468))
         (view (intern-in-package-of-symbol
                (concatenate 'string prefix "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (lemma (intern-in-package-of-symbol
                 (concatenate 'string prefix "READS-THE-RETAINED-FIELDS") 'fq468))
         (outs '(fq468-outputs envs initst))
         (exponents `(fq468-projection-tile-pin 'exponent-bank (,view) k ,outs))
         (multipliers `(fq468-projection-tile-pin 'multiplier-bank (,view) k ,outs)))
    `(local
      (defthm ,lemma
        (let* ((outs (fq468-outputs envs initst))
               (map (fq468-g50-projection-metadata-tile-view ,tile))
               (fields (fq468-projection-metadata-bank-row 16 row map k outs)))
          (implies (and (unsigned-byte-p 4 row)
                        (integerp (car fields)) (integerp (cdr fields))
                        (fq468-clock (fq468-g50-projection-metadata-tile-constraints ,tile) k envs outs)
                        (equal (fq468-projection-tile-pin 'read-seen map k outs) 1)
                        (equal (fq468-projection-tile-pin 'read-row-seen map k outs) row))
                   (equal (fq468-g50-projection-tile-metadata-result ,tile (+ 2 k) outs) fields)))
        :hints (("Goal"
                 :use ((:instance ,native (base-cycle k) (base-cycle+2 (+ 2 k))
                                  (exp-hi (4vec->upper ,exponents)) (exp-lo (4vec->lower ,exponents))
                                  (mul-hi (4vec->upper ,multipliers)) (mul-lo (4vec->lower ,multipliers)))
                       (:instance fq468-projection-tile-metadata-bank-rails-have-the-native-widths
                                  (tile ,tile) (outs ,outs)))
                 :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-tile-pin
                                  fq468-projection-metadata-bank-row fq468-frame-buffer-pin
                                  fq468-g50-projection-metadata-tile-view fq468-g50-projection-metadata-tile-constraints
                                  fq468-g50-projection-tile-metadata-result)
                                 (g50-candidate-board-fsm fsm-eval lhs-eval-zx nth nthcdr take fix
                                  4vec 4vec->upper 4vec->lower 4vec-part-select unsigned-byte-p
                                  lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                 :do-not-induct t))
        :rule-classes nil))))

(fq468-prove-projection-native-metadata-read 0)
(fq468-prove-projection-native-metadata-read 1)
(fq468-prove-projection-native-metadata-read 2)
(fq468-prove-projection-native-metadata-read 3)

(defthm fq468-g50-projection-tile-registered-metadata-comes-from-its-addressed-row
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-g50-projection-metadata-tile-view tile))
         (fields (fq468-projection-metadata-bank-row 16 row map k outs)))
    (implies (and (unsigned-byte-p 2 tile) (unsigned-byte-p 4 row)
                  (integerp (car fields)) (integerp (cdr fields))
                  (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) k envs outs)
                  (equal (fq468-projection-tile-pin 'read-seen map k outs) 1)
                  (equal (fq468-projection-tile-pin 'read-row-seen map k outs) row))
             (equal (fq468-g50-projection-tile-metadata-result tile (+ 2 k) outs) fields)))
  :hints (("Goal"
           :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :use (fq468-g50-tile-0-metadata-reads-the-retained-fields
                 fq468-g50-tile-1-metadata-reads-the-retained-fields
                 fq468-g50-tile-2-metadata-reads-the-retained-fields
                 fq468-g50-tile-3-metadata-reads-the-retained-fields)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-clock fq468-projection-tile-pin
                            fq468-g50-projection-metadata-tile-view fq468-g50-projection-metadata-tile-constraints
                            fq468-g50-projection-tile-metadata-result fq468-projection-metadata-bank-row))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-model-metadata-multiplier-is-integer
  (integerp (acl2::ssv-meta-multiplier meta row))
  :hints (("Goal" :in-theory (enable acl2::ssv-meta-multiplier acl2::ssv-bits)))
  :rule-classes :type-prescription))

(defund fq468-projection-metadata-emitted-lane (reader-map emit outs)
  (+ (* 8 (fq468-frame-buffer-pin reader-map 'metadata-word-index emit outs))
     (fq468-frame-buffer-pin reader-map 'metadata-slot emit outs)))

(defthm fq468-g50-ordered-projection-image-supplies-the-registered-row-metadata
  (let* ((outs (fq468-outputs envs initst))
         (owner-map (fq468-datapath-ddr-edge-fsm-output-map))
         (reader-map (fq468-projection-metadata-reader-edge-fsm-output-map))
         (header-map (fq468-projection-metadata-header-edge-fsm-output-map))
         (emit (fq468-after-clocks n k))
         (lane (fq468-projection-metadata-emitted-lane reader-map emit outs))
         (tile (logtail 4 lane))
         (row (loghead 4 lane))
         (tile-map (fq468-g50-projection-metadata-tile-view tile))
         (read-clock (fq468-after-clocks tile-ages tile-k))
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
          (fq468-clock (fq468-g50-projection-metadata-tile-constraints tile) read-clock envs outs)
          (equal (fq468-projection-tile-pin 'read-seen tile-map read-clock outs) 1)
          (equal (fq468-projection-tile-pin 'read-row-seen tile-map read-clock outs) row))
     (equal (fq468-g50-projection-tile-metadata-result tile (+ 2 read-clock) outs)
            (cons (loghead 8 (+ input-exp (acl2::ssv-meta-exponent meta lane) -15))
                  (acl2::ssv-meta-multiplier meta lane)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-ordered-metadata-response-supplies-the-retained-tile-row
                            (owner-map (fq468-datapath-ddr-edge-fsm-output-map))
                            (reader-map (fq468-projection-metadata-reader-edge-fsm-output-map))
                            (header-map (fq468-projection-metadata-header-edge-fsm-output-map))
                            (tile-map (fq468-g50-projection-metadata-tile-view
                                       (logtail 4 (fq468-projection-metadata-emitted-lane
                                                   (fq468-projection-metadata-reader-edge-fsm-output-map)
                                                   (fq468-after-clocks n k) (fq468-outputs envs initst)))))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-tile-registered-metadata-comes-from-its-addressed-row
                            (k (fq468-after-clocks tile-ages tile-k))
                            (tile (logtail 4 (fq468-projection-metadata-emitted-lane
                                              (fq468-projection-metadata-reader-edge-fsm-output-map)
                                              (fq468-after-clocks n k) (fq468-outputs envs initst))))
                            (row (loghead 4 (fq468-projection-metadata-emitted-lane
                                             (fq468-projection-metadata-reader-edge-fsm-output-map)
                                             (fq468-after-clocks n k) (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-projection-metadata-emitted-lane)
                           (fq468-outputs fq468-after-clocks fq468-clock fq468-projection-tile-pin
                            fq468-frame-buffer-pin fq468-projection-metadata-bank-row
                            fq468-projection-model-region-invariant fq468-projection-metadata-word-invariant
                            fq468-projection-metadata-reader-clock fq468-projection-metadata-window
                            fq468-projection-metadata-bank-window fq468-projection-metadata-write-data
                            fq468-projection-metadata-source-power fq468-projection-metadata-emits-p
                            fq468-g50-projection-metadata-tile-view fq468-g50-projection-metadata-tile-constraints
                            fq468-g50-projection-tile-metadata-result fq468-frame-buffer-latest-clock
                            fq468-projection-header-row acl2::ssv-region acl2::ssv-meta-exponent
                            acl2::ssv-meta-multiplier qpw-wordsp loghead logtail))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
