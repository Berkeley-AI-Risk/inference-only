(in-package "SV")

(include-book "projection-native-scale-tags" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-projection-native-scale-operands-defined (k outs)
  (let ((view (fq468-g50-projection-native-postscale-view)))
    (and (unsigned-byte-p 6 (fq468-projection-tile-pin 'row-1 view k outs))
         (unsigned-byte-p 25 (fq468-projection-tile-pin 'low-operand view k outs))
         (unsigned-byte-p 27 (fq468-projection-tile-pin 'high-operand view k outs))
         (unsigned-byte-p 16 (fq468-projection-tile-pin 'scale-operand view k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'exp-1 view k outs)))))

(defund fq468-projection-native-scale-products-defined (k outs)
  (let ((view (fq468-g50-projection-native-postscale-view)))
    (and (unsigned-byte-p 6 (fq468-projection-tile-pin 'row-2 view k outs))
         (unsigned-byte-p 48 (fq468-projection-tile-pin 'low-product view k outs))
         (unsigned-byte-p 48 (fq468-projection-tile-pin 'high-product view k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'exp-2 view k outs)))))

(defund fq468-projection-native-scale-result-defined (k outs)
  (let ((view (fq468-g50-projection-native-postscale-view)))
    (and (unsigned-byte-p 6 (fq468-projection-tile-pin 'row-3 view k outs))
         (unsigned-byte-p 50 (fq468-projection-tile-pin 'scale-result view k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'exp-3 view k outs)))))

(local (fgl::def-fgl-thm fq468-projection-postscale-positive-operands-have-zero-sign
  (implies (and (unsigned-byte-p 25 low) (unsigned-byte-p 16 multiplier))
           (and (unsigned-byte-p 27 low) (unsigned-byte-p 18 multiplier)
                (equal (logext 27 low) low) (equal (logext 18 multiplier) multiplier)))
  :rule-classes nil))

(local (defthm fq468-projection-native-scale-shifted-products-keep-the-signed-value
  (and (equal (logext 48 (loghead 48 value)) (logext 48 value))
       (equal (logext 50 (loghead 50 value)) (logext 50 value)))
  :hints (("Goal" :in-theory (enable bitops::cancel-loghead-under-logext)))))

(defthm fq468-g50-native-scale-advances-the-exact-signed-products
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (next (+ 2 k)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (fq468-projection-scale-advance view k outs)
                  (implies (fq468-projection-scale-valid 1 view k outs)
                           (fq468-projection-native-scale-operands-defined k outs)))
             (equal (nth 2 (fq468-projection-scale-captured-stages view tiles next outs))
                    (fq468-projection-scale-products
                     (nth 1 (fq468-projection-scale-captured-stages view tiles k outs))))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                 (:instance fq468-g50-postscale-registers-both-signed-products-with-their-row
                            (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-projection-postscale-positive-operands-have-zero-sign
                            (low (fq468-projection-tile-pin 'low-operand (fq468-g50-projection-native-postscale-view)
                                                            k (fq468-outputs envs initst)))
                            (multiplier (fq468-projection-tile-pin 'scale-operand (fq468-g50-projection-native-postscale-view)
                                                                   k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-native-scale-operands-defined fq468-projection-scale-advance
                            fq468-projection-scale-captured-stages fq468-projection-scale-products fq468-projection-scale-valid
                            fq468-g50-projection-native-postscale-view fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logbitp logext
                            fq468-projection-scale-tile-data svex-envlists-ovtestsimilar
                            lhprobe-constraintlist-overridemux-eval unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-scale-advances-the-exact-registered-sum
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (next (+ 2 k)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (fq468-projection-scale-advance view k outs)
                  (implies (fq468-projection-scale-valid 2 view k outs)
                           (fq468-projection-native-scale-products-defined k outs)))
             (equal (nth 3 (fq468-projection-scale-captured-stages view tiles next outs))
                    (fq468-projection-scale-add-products
                     (nth 2 (fq468-projection-scale-captured-stages view tiles k outs))))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                 (:instance fq468-g50-postscale-adds-both-products-and-retains-the-exponent
                            (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-native-scale-products-defined fq468-projection-scale-advance
                            fq468-projection-scale-captured-stages fq468-projection-scale-add-products
                            fq468-projection-scale-valid fq468-g50-projection-native-postscale-view fq468-projection-tile-pin
                            fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logbitp logext
                            fq468-projection-scale-tile-data svex-envlists-ovtestsimilar
                            lhprobe-constraintlist-overridemux-eval unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defmacro fq468-prove-native-scale-slot-stall (name stage defined edge)
  `(defthm ,name
     (let* ((outs (fq468-outputs envs initst))
            (view (fq468-g50-projection-native-postscale-view)))
       (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                     (not (fq468-projection-scale-advance view k outs))
                     (implies (fq468-projection-scale-valid ,stage view k outs) (,defined k outs)))
                (equal (nth ,stage (fq468-projection-scale-captured-stages view tiles (+ 2 k) outs))
                       (nth ,stage (fq468-projection-scale-captured-stages view tiles k outs)))))
     :hints (("Goal"
              :use (fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
                    fq468-g50-native-emit-advance-and-offer-follow-the-retirement-slot
                    (:instance ,edge (base-cycle k) (base-cycle+2 (+ 2 k))))
              :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                               ,defined fq468-projection-scale-advance fq468-projection-scale-captured-stages
                               fq468-projection-scale-valid fq468-g50-projection-native-postscale-view
                               fq468-projection-tile-pin fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map
                               unsigned-byte-p integer-range-p)
                              (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take logbitp logext
                               fq468-projection-scale-tile-data svex-envlists-ovtestsimilar
                               lhprobe-constraintlist-overridemux-eval))
              :do-not-induct t))
     :rule-classes nil))

(fq468-prove-native-scale-slot-stall
 fq468-g50-native-scale-stall-holds-the-operands-slot
 1 fq468-projection-native-scale-operands-defined fq468-g50-postscale-stall-retains-the-split-operands-and-their-tag)
(fq468-prove-native-scale-slot-stall
 fq468-g50-native-scale-stall-holds-the-products-slot
 2 fq468-projection-native-scale-products-defined fq468-g50-postscale-stall-retains-the-signed-products-and-their-tag)
(fq468-prove-native-scale-slot-stall
 fq468-g50-native-scale-stall-holds-the-result-slot
 3 fq468-projection-native-scale-result-defined fq468-g50-postscale-stall-holds-the-registered-result-and-tags)
