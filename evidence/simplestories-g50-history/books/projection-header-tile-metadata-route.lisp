(in-package "SV")

(include-book "projection-native-metadata-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-selected-header-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (read-lane)
    :override-var-bindings ((published-exponents (4vec exp-hi exp-lo))
                            (published-multipliers (4vec mul-hi mul-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (selected-exp selected-multiplier)
    :hyp (and (unsigned-byte-p 512 exp-hi) (unsigned-byte-p 512 exp-lo)
              (unsigned-byte-p 1024 mul-hi) (unsigned-byte-p 1024 mul-lo)
              (integerp (4vec-part-select (* 8 read-lane) 8 (4vec exp-hi exp-lo)))
              (integerp (4vec-part-select (* 16 read-lane) 16 (4vec mul-hi mul-lo))))
    :concl (and (equal selected-exp (4vec-part-select (* 8 read-lane) 8 (4vec exp-hi exp-lo)))
                (equal selected-multiplier
                       (4vec-part-select (* 16 read-lane) 16 (4vec mul-hi mul-lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-adapter-reads-known-fields-of-the-selected-header-lane
    :svtv-spec-thmname fq468-projection-metadata-selected-header-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-tile-write-gates-algebra
    :svtv fq468-projection-metadata-header-edge :svtv-spec fq468-projection-metadata-header-spec
    :input-vars () :spec-override-vars () :override-vars (meta-count)
    :override-var-bindings ((meta-fire 1) (meta-error 0))
    :unsigned-byte-hyps t :output-vars (tile0-write tile1-write tile2-write tile3-write)
    :hyp (< meta-count 64)
    :concl (let ((tile (logtail 4 meta-count)))
             (and (equal tile0-write (if (equal tile 0) 1 0))
                  (equal tile1-write (if (equal tile 1) 1 0))
                  (equal tile2-write (if (equal tile 2) 1 0))
                  (equal tile3-write (if (equal tile 3) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-accepted-scalar-enables-only-its-tile-write
    :svtv-spec-thmname fq468-projection-metadata-tile-write-gates-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(local (defthm fq468-projection-header-tile-route-probe-aliases
  (let ((header (fq468-projection-metadata-header-edge-fsm-output-map))
        (tile-map (fq468-g50-projection-metadata-tile-view tile)))
    (implies (unsigned-byte-p 2 tile)
             (and (equal (cadr (hons-get 'parent-exponents header)) (cadr (hons-get 'header-exponents header)))
                  (equal (cadr (hons-get 'parent-multipliers header)) (cadr (hons-get 'header-multipliers header)))
                  (equal (cadr (hons-get 'engine-meta-exp header)) (cadr (hons-get 'selected-exp header)))
                  (equal (cadr (hons-get 'write-multiplier tile-map)) (cadr (hons-get 'selected-multiplier header)))
                  (equal (cadr (hons-get 'write-exponent tile-map)) (cadr (hons-get 'tile-source-exp header))))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (enable fq468-projection-metadata-header-edge-fsm-output-map
                              fq468-g50-projection-metadata-tile-view unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-header-route-rails-have-the-native-widths
  (let* ((view (fq468-projection-metadata-header-edge-fsm-output-map))
         (exps (fq468-frame-buffer-pin view 'parent-exponents k outs))
         (muls (fq468-frame-buffer-pin view 'parent-multipliers k outs)))
    (and (unsigned-byte-p 512 (4vec->upper exps)) (unsigned-byte-p 512 (4vec->lower exps))
         (unsigned-byte-p 1024 (4vec->upper muls)) (unsigned-byte-p 1024 (4vec->lower muls))))
  :hints (("Goal" :in-theory (enable fq468-frame-buffer-pin lhs-eval-zx
                                     4vec-concat 4vec-zero-ext unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-header-route-reconstructs-the-sampled-rails
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local (defthm fq468-projection-selected-exponent-is-a-byte-when-defined
  (implies (integerp (4vec-concat 8 sampled 0))
           (unsigned-byte-p 8 (4vec-concat 8 sampled 0)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower logapp)))))

(defthm fq468-g50-projection-selected-header-lane-supplies-the-tile-write-data
  (let* ((outs (fq468-outputs envs initst))
         (header (fq468-projection-metadata-header-edge-fsm-output-map))
         (tile-map (fq468-g50-projection-metadata-tile-view tile))
         (fields (fq468-projection-header-row lane header k outs))
         (act (fq468-frame-buffer-pin header 'engine-act-exp k outs)))
    (implies (and (unsigned-byte-p 2 tile) (unsigned-byte-p 6 lane)
                  (fq468-clock (fq468-projection-metadata-header-edge-fsm-constraints) k envs outs)
                  (equal (fq468-frame-buffer-pin header 'parent-lane k outs) lane)
                  (integerp (car fields)) (integerp (cdr fields))
                  (unsigned-byte-p 8 act) (equal (logext 8 act) input-exp)
                  (unsigned-byte-p 6 (fq468-frame-buffer-pin header 'engine-meta-count k outs))
                  (unsigned-byte-p 1 (fq468-frame-buffer-pin header 'engine-meta-fire k outs))
                  (unsigned-byte-p 1 (fq468-frame-buffer-pin header 'engine-meta-error k outs)))
             (equal (fq468-projection-metadata-write-data tile-map k outs)
                    (cons (loghead 8 (fq468-projection-metadata-source-power input-exp fields))
                          (cdr fields)))))
  :hints (("Goal"
           :use (fq468-projection-header-tile-route-probe-aliases
                 (:instance fq468-projection-header-route-rails-have-the-native-widths
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-metadata-selects-the-tile-and-source-exponent
                            (base-cycle k))
                 (:instance fq468-g50-projection-adapter-reads-known-fields-of-the-selected-header-lane
                            (base-cycle k)
                            (exp-hi (4vec->upper (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'parent-exponents k (fq468-outputs envs initst))))
                            (exp-lo (4vec->lower (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'parent-exponents k (fq468-outputs envs initst))))
                            (mul-hi (4vec->upper (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'parent-multipliers k (fq468-outputs envs initst))))
                            (mul-lo (4vec->lower (fq468-frame-buffer-pin
                                                 (fq468-projection-metadata-header-edge-fsm-output-map)
                                                 'parent-multipliers k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-frame-buffer-pin fq468-projection-header-row
                            fq468-projection-metadata-write-data fq468-projection-metadata-source-power)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            4vec 4vec->upper 4vec->lower 4vec-part-select logext loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-tile-write-probe (tile)
  (case tile (0 'tile0-write) (1 'tile1-write) (2 'tile2-write) (3 'tile3-write) (otherwise nil)))

(local (defthm fq468-projection-tile-store-pins-match-the-engine-route
  (let* ((header (fq468-projection-metadata-header-edge-fsm-output-map))
         (view (fq468-g50-projection-metadata-tile-view tile)))
    (implies (unsigned-byte-p 2 tile)
             (and (equal (cadr (hons-get 'write-seen view))
                         (cadr (hons-get (fq468-projection-tile-write-probe tile) header)))
                  (equal (cadr (hons-get 'write-row-seen view))
                         (cadr (hons-get 'tile-lane header))))))
  :hints (("Goal" :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :in-theory (enable fq468-projection-metadata-header-edge-fsm-output-map
                              fq468-g50-projection-metadata-tile-view fq468-projection-tile-write-probe
                              unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-tile-store-count-has-the-correct-low-four-bits
  (implies (integerp count)
           (equal (4vec-concat 4 count 0) (loghead 4 count)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower logapp)))))

(local (defthm fq468-projection-tile-store-ordinal-probe-is-the-low-four-count-bits
  (let* ((header (fq468-projection-metadata-header-edge-fsm-output-map))
         (count (fq468-frame-buffer-pin header 'engine-meta-count k outs)))
    (implies (integerp count)
             (equal (fq468-frame-buffer-pin header 'tile-lane k outs) (loghead 4 count))))
  :hints (("Goal"
           :use (fq468-g50-projection-tile-metadata-lane-follows-the-engine-count
                 (:instance lhs-concat-correct-zero
                            (w 4) (y nil) (env (nth k outs))
                            (x (cadr (hons-get 'engine-meta-count
                                              (fq468-projection-metadata-header-edge-fsm-output-map))))))
           :in-theory (e/d (fq468-frame-buffer-pin lhs-concat-correct-zero)
                           (lhs-eval-zx lhs-eval-zx-of-cons lhs-concat (:executable-counterpart lhs-concat)
                            fq468-projection-metadata-header-edge-fsm-output-map 4vec-concat loghead))))
  :rule-classes nil))

(local (defthm fq468-projection-valid-metadata-ordinal-selects-one-of-four-tiles
  (implies (unsigned-byte-p 6 lane)
           (let ((tile (logtail 4 lane)))
             (or (equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 2) (acl2::size 4) (acl2::i lane)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (logtail bitops::unsigned-byte-p-of-logtail))))
  :rule-classes nil))

(defthm fq468-g50-accepted-engine-metadata-stores-its-ordinal-tile-row
  (let* ((outs (fq468-outputs envs initst))
         (header (fq468-projection-metadata-header-edge-fsm-output-map))
         (tile (logtail 4 lane))
         (row (loghead 4 lane))
         (view (fq468-g50-projection-metadata-tile-view tile)))
    (implies (and (unsigned-byte-p 6 lane)
                  (fq468-clock (fq468-projection-metadata-header-edge-fsm-constraints) k envs outs)
                  (equal (fq468-frame-buffer-pin header 'engine-meta-fire k outs) 1)
                  (equal (fq468-frame-buffer-pin header 'engine-meta-error k outs) 0)
                  (equal (fq468-frame-buffer-pin header 'engine-meta-count k outs) lane))
             (fq468-frame-buffer-transfers :write nil row view k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-accepted-scalar-enables-only-its-tile-write (base-cycle k))
                 fq468-projection-valid-metadata-ordinal-selects-one-of-four-tiles
                 (:instance fq468-projection-tile-store-ordinal-probe-is-the-low-four-count-bits
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-tile-store-pins-match-the-engine-route (tile (logtail 4 lane))))
           :cases ((equal (logtail 4 lane) 0) (equal (logtail 4 lane) 1)
                   (equal (logtail 4 lane) 2) (equal (logtail 4 lane) 3))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-frame-buffer-pin fq468-frame-buffer-transfers
                            fq468-projection-tile-write-probe unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix loghead logtail
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
