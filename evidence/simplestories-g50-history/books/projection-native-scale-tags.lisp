(in-package "SV")

(include-book "projection-native-emit-output" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Each stalled slot has an independent hold equation. Undefined payload in
; another slot need not be made defined before using any of these equations.
(defmacro fq468-prove-native-scale-slot-hold (algebra edge old next)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
         :input-vars () :spec-override-vars () :override-vars ,old
         :override-var-bindings ((advance 0)) :unsigned-byte-hyps t :output-vars ,next
         :concl (and ,@(pairlis$ (make-list (len old) :initial-element 'equal)
                                  (pairlis$ next (pairlis$ old (make-list (len old) :initial-element nil)))))))
     (make-event
      '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-native-scale-slot-hold
  fq468-projection-postscale-stage-zero-hold-algebra
  fq468-g50-postscale-stall-retains-the-selected-tile-and-issued-row
  (tile row-0) (next-tile next-row-0))
 (fq468-prove-native-scale-slot-hold
  fq468-projection-postscale-stage-one-hold-algebra
  fq468-g50-postscale-stall-retains-the-split-operands-and-their-tag
  (low high multiplier row-1 exp-1) (next-low next-high next-multiplier next-row-1 next-exp-1))
 (fq468-prove-native-scale-slot-hold
  fq468-projection-postscale-stage-two-hold-algebra
  fq468-g50-postscale-stall-retains-the-signed-products-and-their-tag
  (low-p high-p row-2 exp-2) (next-low-p next-high-p next-row-2 next-exp-2)))

(defthm fq468-g50-native-emit-shifts-the-physical-postscale-valid-bits
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (valid (fq468-projection-tile-pin 'scale-valid view k outs))
         (issue (fq468-projection-tile-pin 'issue view k outs)))
    (implies (fq468-projection-native-emit-inputs lanes k envs outs)
             (and (unsigned-byte-p 4 valid) (unsigned-byte-p 1 issue)
                  (equal (fq468-projection-tile-pin 'scale-valid view (+ 2 k) outs)
                         (if (fq468-projection-scale-advance view k outs)
                             (loghead 4 (+ (* 2 valid) issue))
                           valid)))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-advance-and-offer-follow-the-retirement-slot
                 fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
                 (:instance fq468-g50-postscale-validity-advances-holds-or-clears
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-emit-clock fq468-projection-scale-advance
                            fq468-g50-projection-native-postscale-view fq468-projection-engine-phase
                            fq468-projection-tile-pin fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(local (fgl::def-fgl-thm fq468-projection-four-valid-bits-shift-one-slot
  (implies (and (unsigned-byte-p 4 valid) (unsigned-byte-p 1 issue))
           (let ((next (loghead 4 (+ (* 2 valid) issue))))
             (and (iff (logbitp 0 next) (equal issue 1))
                  (iff (logbitp 1 next) (logbitp 0 valid))
                  (iff (logbitp 2 next) (logbitp 1 valid))
                  (iff (logbitp 3 next) (logbitp 2 valid)))))
  :rule-classes nil))

(defthm fq468-g50-native-emit-validity-follows-each-issued-or-held-slot
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (advance (fq468-projection-scale-advance view k outs))
         (issue (equal (fq468-projection-tile-pin 'issue view k outs) 1))
         (next (+ 2 k)))
    (implies (fq468-projection-native-emit-inputs lanes k envs outs)
             (and (iff (fq468-projection-scale-valid 0 view next outs)
                       (if advance issue (fq468-projection-scale-valid 0 view k outs)))
                  (iff (fq468-projection-scale-valid 1 view next outs)
                       (fq468-projection-scale-valid (if advance 0 1) view k outs))
                  (iff (fq468-projection-scale-valid 2 view next outs)
                       (fq468-projection-scale-valid (if advance 1 2) view k outs))
                  (iff (fq468-projection-scale-valid 3 view next outs)
                       (fq468-projection-scale-valid (if advance 2 3) view k outs)))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-shifts-the-physical-postscale-valid-bits
                 (:instance fq468-projection-four-valid-bits-shift-one-slot
                            (valid (fq468-projection-tile-pin 'scale-valid (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst)))
                            (issue (fq468-projection-tile-pin 'issue (fq468-g50-projection-native-postscale-view)
                                                             k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-scale-valid)
                           (fq468-projection-native-emit-inputs fq468-projection-tile-pin
                            fq468-projection-scale-advance fq468-outputs loghead logbitp unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-emit-issues-the-row-and-selects-its-physical-tile
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (ordinal (fq468-projection-emit-count view k outs)))
    (implies (and (fq468-projection-native-emit-inputs lanes k envs outs)
                  (equal (fq468-projection-tile-pin 'issue view k outs) 1))
             (and (unsigned-byte-p 6 ordinal)
                  (equal (fq468-projection-tile-pin 'row-0 view (+ 2 k) outs) (loghead 6 ordinal))
                  (equal (fq468-projection-tile-pin 'selected-tile view (+ 2 k) outs)
                         (logtail 4 (loghead 6 ordinal))))))
  :hints (("Goal"
           :use (fq468-g50-native-emit-counts-ordered-issues-and-stops-on-the-last-retirement
                 (:instance fq468-g50-postscale-issue-retains-the-selected-tile-and-row
                            (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-emit-inputs fq468-projection-native-postscale-release
                            fq468-projection-emit-clock fq468-projection-emit-count fq468-projection-scale-advance
                            fq468-g50-projection-native-postscale-view fq468-projection-tile-pin
                            fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logtail
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)
