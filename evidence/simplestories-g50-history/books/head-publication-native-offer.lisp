(in-package "SV")

(include-book "head-publication-native-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-head-clock-theorem
  fq468-g50-head-selector-outside-winner-closes-the-offer fq468-head-selector-no-winner-algebra
  :variables (phase)
  :bindings ()
  :hyp (not (equal phase 2))
  :outputs (winner-valid)
  :concl (equal winner-valid 0)))

(defthm fq468-g50-head-scan-clocks-cannot-offer-a-winner-to-the-shell
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-head-shell-clock-fsm-output-map)))
    (implies (and (fq468-g50-head-shell-clock-environment k envs outs)
                  (fq468-head-selector-clock argmax k outs))
             (equal (fq468-projection-tile-pin 'wv-seen shell k outs) 0)))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-selector-outside-winner-closes-the-offer (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-shell-clock-environment fq468-head-selector-clock
                            fq468-g50-head-argmax-clock-view fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-selector-rows-clock fq468-head-selector-compare-clock))
           :do-not-induct t))
  :rule-classes nil)

; The selector window is proved from the end of its transcript. The shell
; consumes its suffix one clock at a time, starting at the last-row handoff.
(defthm fq468-head-selector-window-suffix
  (implies (and (natp n) (natp skip) (natp k)
                (fq468-head-selector-window (+ skip n) k argmax outs))
           (fq468-head-selector-window n (+ k (* 2 skip)) argmax outs))
  :hints (("Goal" :induct (fq468-head-selector-window n (+ k (* 2 skip)) argmax outs)
           :in-theory (disable fq468-head-selector-clock))
          ("Subgoal *1/2" :expand ((fq468-head-selector-window (+ skip n) k argmax outs))))
  :rule-classes nil)

(defthm fq468-head-selector-window-starts-with-a-scan-clock
  (implies (and (posp n) (natp k) (fq468-head-selector-window n k argmax outs))
           (fq468-head-selector-clock argmax k outs))
  :hints (("Goal" :induct (fq468-head-selector-window n k argmax outs)
           :in-theory (disable fq468-head-selector-clock)))
  :rule-classes nil)

(defthm fq468-g50-head-terminal-winner-transfer-is-the-eligible-offer
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view)))
    (implies (and (fq468-g50-head-publication-input-sample k envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (unsigned-byte-p 12 (fq468-projection-tile-pin 'tape-count shell k outs)))
             (equal (fq468-projection-tile-pin 'winner-transfer shell k outs)
                    (if (fq468-g50-head-publication-needs-winner k outs) 1 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-terminal-acknowledgements-authorize-the-selected-token
                            (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-publication-input-sample fq468-g50-head-shell-live-clock
                            fq468-g50-head-shell-clock-environment fq468-g50-head-publication-view
                            fq468-g50-head-publication-needs-winner fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            nth nthcdr fix acl2::zp-open unsigned-byte-p integer-range-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
