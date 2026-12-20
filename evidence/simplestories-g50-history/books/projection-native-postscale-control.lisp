(in-package "SV")

(include-book "projection-native-terminal-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-postscale-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-postscale-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Payload and row flops have no reset. Establish the gates and the empty
; pipeline through drain without reading an invalid lane's row or payload.
(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-handshake-gates-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (phase live valid ready)
     :unsigned-byte-hyps t :output-vars (advance-seen offered-valid)
     :concl (and (equal advance-seen (if (or (equal ready 1) (not (logbitp 3 valid))) 1 0))
                 (equal offered-valid
                        (if (and (equal phase 4) (equal live 1) (logbitp 3 valid)) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-offer-and-advance-are-independent-of-invalid-row-payload
     :svtv-spec-thmname fq468-projection-postscale-handshake-gates-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-start-clears-issue-control-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (phase 0)
                             (start 1) (descriptor-ok 1) (clear 0) (control-error 0))
     :unsigned-byte-hyps t :output-vars (next-issue-row next-valid next-phase)
     :concl (and (equal next-issue-row 0) (equal next-valid 0) (equal next-phase 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-legal-start-initializes-the-issue-cursor-and-valid-bits
     :svtv-spec-thmname fq468-projection-postscale-start-clears-issue-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-pre-emit-keeps-issue-control-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (phase issue-row)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear 0) (control-error 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (issue-seen next-issue-row next-valid)
     :hyp (and (< 0 phase) (< phase 4))
     :concl (and (equal issue-seen 0) (equal next-issue-row issue-row) (equal next-valid 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-preserves-the-empty-pipeline-and-cursor-before-emit
     :svtv-spec-thmname fq468-projection-postscale-pre-emit-keeps-issue-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-cold-retirement-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (valid live lanes issue-row advance)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (phase 4)
                             (clear 0) (control-error 0))
     :unsigned-byte-hyps t :output-vars (issue-seen next-issue-row next-phase next-lanes)
     :hyp (and (< 0 lanes) (<= lanes 64) (not (logbitp 3 valid)))
     :concl (let ((issue (if (and (equal live 1) (equal advance 1) (< issue-row lanes)) 1 0)))
              (and (equal issue-seen issue) (equal next-issue-row (+ issue-row issue))
                   (equal next-phase 4) (equal next-lanes lanes)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-counts-issues-while-the-retirement-slot-is-invalid
     :svtv-spec-thmname fq468-projection-postscale-cold-retirement-algebra :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-g50-projection-native-postscale-view ()
  (fq468-projection-rename-probes
   '((phase . phase-seen) (live . live-seen) (scale-advance . advance-seen) (issue . issue-seen)
     (issue-row . issue-row-seen) (valid-lanes . lanes-seen) (scale-valid . valid-seen) (result-ready . ready-seen)
     (clear . clear-seen) (control-error . control-error-seen) (reset-n . reset-low-seen)
     (start-fire . start-seen) (descriptor-ok . descriptor-ok-seen) (row-base . base-seen)
     (selected-tile . tile-seen) (row-0 . row-0-seen) (row-1 . row-1-seen) (row-2 . row-2-seen) (row-3 . row-3-seen)
     (exp-1 . exp-1-seen) (exp-2 . exp-2-seen) (exp-3 . exp-3-seen)
     (low-operand . low-seen) (high-operand . high-seen) (scale-operand . multiplier-seen)
     (low-product . low-p-seen) (high-product . high-p-seen) (scale-result . raw-seen)
     (result-valid . offered-valid) (result-row . offered-row) (result-raw . offered-raw)
     (result-exponent . offered-exponent) (result-last . offered-last))
   (fq468-projection-postscale-ports-fsm-output-map)))

(defund fq468-projection-native-postscale-release (k envs outs)
  (let ((ports (fq468-projection-postscale-ports-fsm-output-map)))
    (and (fq468-clock (fq468-projection-postscale-ports-fsm-constraints) k envs outs)
         (equal (fq468-projection-tile-pin 'reset-low-seen ports k outs) 1)
         (equal (fq468-projection-tile-pin 'reset-rise-seen ports (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'reset-after-seen ports (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'clear-seen ports k outs) 0)
         (equal (fq468-projection-tile-pin 'control-error-seen ports k outs) 0))))

(defund fq468-projection-native-postscale-start (k envs outs)
  (let ((view (fq468-g50-projection-native-postscale-view)))
    (and (fq468-projection-native-postscale-release k envs outs)
         (equal (fq468-projection-engine-phase view k outs) 0)
         (equal (fq468-projection-tile-pin 'start-fire view k outs) 1)
         (equal (fq468-projection-tile-pin 'descriptor-ok view k outs) 1))))

(defund fq468-projection-native-postscale-prelude (k envs outs)
  (let* ((view (fq468-g50-projection-native-postscale-view))
         (phase (fq468-projection-engine-phase view k outs)))
    (and (fq468-projection-native-postscale-release k envs outs)
         (unsigned-byte-p 3 phase) (< 0 phase) (< phase 4))))

(defthm fq468-g50-native-postscale-start-sets-zero-issue-rank-and-an-empty-pipeline
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (fq468-projection-native-postscale-start k envs outs)
             (and (equal (fq468-projection-tile-pin 'issue-row view (+ 2 k) outs) 0)
                  (equal (fq468-projection-tile-pin 'scale-valid view (+ 2 k) outs) 0)
                  (equal (fq468-projection-engine-phase view (+ 2 k) outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-postscale-legal-start-initializes-the-issue-cursor-and-valid-bits
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-postscale-start fq468-projection-native-postscale-release
                            fq468-g50-projection-native-postscale-view fq468-projection-engine-phase
                            fq468-projection-tile-pin fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-postscale-prelude-keeps-zero-issue-rank-and-an-empty-pipeline
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view)))
    (implies (and (fq468-projection-native-postscale-prelude k envs outs)
                  (equal (fq468-projection-tile-pin 'issue-row view k outs) 0)
                  (equal (fq468-projection-tile-pin 'scale-valid view k outs) 0))
             (and (equal (fq468-projection-tile-pin 'issue view k outs) 0)
                  (equal (fq468-projection-tile-pin 'issue-row view (+ 2 k) outs) 0)
                  (equal (fq468-projection-tile-pin 'scale-valid view (+ 2 k) outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-postscale-preserves-the-empty-pipeline-and-cursor-before-emit
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-postscale-prelude fq468-projection-native-postscale-release
                            fq468-g50-projection-native-postscale-view fq468-projection-engine-phase
                            fq468-projection-tile-pin fq468-clock fq468-outputs fq468-projection-postscale-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-postscale-prelude-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-native-postscale-prelude-window (1- n) k envs outs)
         (fq468-projection-native-postscale-prelude (+ k (* 2 (1- n))) envs outs))))

(defthm fq468-g50-native-postscale-enters-emit-with-zero-issue-rank-and-an-empty-pipeline
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-g50-projection-native-postscale-view))
         (first (+ 2 k))
         (end (+ first (* 2 n))))
    (implies (and (natp n) (fq468-projection-native-postscale-start k envs outs)
                  (fq468-projection-native-postscale-prelude-window n first envs outs))
             (and (equal (fq468-projection-tile-pin 'issue-row view end outs) 0)
                  (equal (fq468-projection-tile-pin 'scale-valid view end outs) 0)
                  (equal (fq468-projection-scale-captured-stages view tiles end outs) '(nil nil nil nil)))))
  :hints (("Goal"
           :induct (fq468-projection-native-postscale-prelude-window n (+ 2 k) envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-projection-scale-captured-stages fq468-projection-scale-valid)
                           (fq468-outputs fq468-projection-native-postscale-start fq468-projection-native-postscale-prelude
                            fq468-projection-scale-tile-data fq468-projection-tile-pin logbitp)))
          ("Subgoal *1/1" :use fq468-g50-native-postscale-start-sets-zero-issue-rank-and-an-empty-pipeline)
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-native-postscale-prelude-keeps-zero-issue-rank-and-an-empty-pipeline
                            (k (+ 2 k (* 2 (1- n))))))))
  :rule-classes nil)
