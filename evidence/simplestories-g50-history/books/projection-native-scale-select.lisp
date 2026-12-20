(in-package "SV")

(include-book "projection-native-scale-tags" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-postscale-tile-retention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-g50-projection-native-scale-tile-view (tile)
  (fq468-projection-rename-probes '((dot . dot-seen) (multiplier . multiplier-seen) (exponent . exponent-seen))
                                (fq468-g50-projection-selected-postscale-view tile)))

(defund fq468-g50-projection-native-scale-tiles ()
  (list (fq468-g50-projection-native-scale-tile-view 0)
        (fq468-g50-projection-native-scale-tile-view 1)
        (fq468-g50-projection-native-scale-tile-view 2)
        (fq468-g50-projection-native-scale-tile-view 3)))

(defund fq468-projection-native-scale-selection-defined (k outs)
  (let* ((view (fq468-g50-projection-native-postscale-view))
         (tile (fq468-projection-tile-pin 'selected-tile view k outs)))
    (and (unsigned-byte-p 6 (fq468-projection-tile-pin 'row-0 view k outs))
         (unsigned-byte-p 2 tile)
         (fq468-projection-postscale-operands-defined-p
          (fq468-g50-projection-selected-postscale-operands tile k outs)))))

(local (fgl::def-fgl-thm fq468-native-scale-split-of-the-signed-tile-dot
  (implies (unsigned-byte-p 35 dot)
           (and (equal (loghead 25 (logext 35 dot)) (loghead 25 dot))
                (equal (logext 10 (logtail 25 (logext 35 dot)))
                       (logext 27 (loghead 27 (logext 10 (logtail 25 dot)))))))
  :rule-classes nil))

(defthm fq468-g50-native-scale-advance-captures-the-physical-issued-row
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (tiles (fq468-g50-projection-native-scale-tiles)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (fq468-projection-scale-advance view k outs))
             (equal (nth 0 (fq468-projection-scale-captured-stages view tiles (+ 2 k) outs))
                    (fq468-projection-scale-issued-data view tiles k outs))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                 fq468-g50-native-emit-issues-the-row-and-selects-its-physical-tile)
           :in-theory (e/d (fq468-projection-scale-captured-stages fq468-projection-scale-issued-data
                            fq468-projection-emit-count)
                           (fq468-outputs fq468-projection-native-emit-inputs fq468-projection-scale-valid
                            fq468-projection-scale-advance fq468-projection-scale-tile-data fq468-projection-tile-pin
                            nth loghead logtail))
           :do-not-induct t))
  :rule-classes nil)

(defmacro fq468-prove-native-scale-tile-selection (tile)
  (let* ((suffix (str::natstr tile))
         (alias (intern-in-package-of-symbol
                 (concatenate 'string "FQ468-G50-NATIVE-SCALE-TILE-" suffix "-SELECT-SHARES-THE-PHYSICAL-PORTS") 'fq468))
         (raw (intern-in-package-of-symbol
               (concatenate 'string "FQ468-G50-POSTSCALE-CAPTURES-TILE-" suffix "-SCALARS") 'fq468))
         (clock (intern-in-package-of-symbol
                 (concatenate 'string "FQ468-G50-NATIVE-SCALE-ADVANCE-SPLITS-TILE-" suffix "-DOT-AND-METADATA") 'fq468))
         (tile-map `(fq468-g50-projection-selected-postscale-view ,tile)))
    `(progn
       (local (defthm ,alias
         (let ((view ,tile-map)
               (ports (fq468-projection-postscale-ports-fsm-output-map)))
           (and (equal (cadr (hons-get 'advance-seen view)) (cadr (hons-get 'advance-seen ports)))
                (equal (cadr (hons-get 'valid-seen view)) (cadr (hons-get 'valid-seen ports)))
                (equal (cadr (hons-get 'selected-seen view)) (cadr (hons-get 'tile-seen ports)))
                (equal (cadr (hons-get 'row-seen view)) (cadr (hons-get 'row-0-seen ports)))
                (equal (cadr (hons-get 'next-row view)) (cadr (hons-get 'row-1-seen ports)))
                (equal (cadr (hons-get 'next-low view)) (cadr (hons-get 'low-seen ports)))
                (equal (cadr (hons-get 'next-high view)) (cadr (hons-get 'high-seen ports)))
                (equal (cadr (hons-get 'next-multiplier view)) (cadr (hons-get 'multiplier-seen ports)))
                (equal (cadr (hons-get 'next-exponent view)) (cadr (hons-get 'exp-1-seen ports)))))
         :hints (("Goal" :in-theory (enable fq468-g50-projection-selected-postscale-view
                                            fq468-projection-postscale-ports-fsm-output-map)))
         :rule-classes nil))
       (defthm ,clock
         (let* ((outs (fq468-outputs envs initst))
                (view (fq468-g50-projection-native-postscale-view))
                (tiles (fq468-g50-projection-native-scale-tiles)))
           (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                         (fq468-projection-scale-advance view k outs)
                         (fq468-projection-scale-valid 0 view k outs)
                         (equal (fq468-projection-tile-pin 'selected-tile view k outs) ,tile)
                         (fq468-projection-native-scale-selection-defined k outs))
                    (equal (nth 1 (fq468-projection-scale-captured-stages view tiles (+ 2 k) outs))
                           (fq468-projection-scale-split-operands
                            (nth 0 (fq468-projection-scale-captured-stages view tiles k outs))))))
         :hints (("Goal"
                  :use (,alias fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                        (:instance ,raw (base-cycle k) (base-cycle+2 (+ 2 k)))
                        (:instance fq468-native-scale-split-of-the-signed-tile-dot
                                   (dot (fq468-projection-tile-pin 'dot-seen ,tile-map k (fq468-outputs envs initst)))))
                  :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                                   fq468-projection-native-scale-selection-defined fq468-projection-postscale-operands-defined-p
                                   fq468-g50-projection-selected-postscale-operands fq468-g50-projection-native-scale-tiles
                                   fq468-g50-projection-native-scale-tile-view fq468-projection-scale-captured-stages
                                   fq468-projection-scale-split-operands fq468-projection-scale-tile-data
                                   fq468-projection-scale-advance fq468-projection-scale-valid fq468-projection-tile-pin
                                   fq468-g50-projection-native-postscale-view fq468-projection-postscale-ports-fsm-output-map
                                   fq468-clock fq468-outputs)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logtail logbitp logext
                                   svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval unsigned-byte-p))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-scale-tile-selection 0)
(fq468-prove-native-scale-tile-selection 1)
(fq468-prove-native-scale-tile-selection 2)
(fq468-prove-native-scale-tile-selection 3)
