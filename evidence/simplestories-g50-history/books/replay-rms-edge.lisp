(in-package "SV")

(include-book "terminal-final-rms-input-word" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-stream-contacts" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Observe the actual transfer, with the same live idle receiver used by
; fq468-terminal-tail-rms-input-controls. This does not require that a
; particular exponent or frame be accepted by the numerical pipeline.
(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-final-rms-live-input-theorem
  fq672-g50-rms-start-transfer-from-shell-phase
  fq672-rms-start-transfer-algebra
  (shell-phase) ((phase 0) (elapsed 0))
  (start-transfer)
  (equal start-transfer (if (equal shell-phase 11) 1 0))
  (or (equal shell-phase 1) (equal shell-phase 11))))

(defthm fq672-g50-live-idle-rms-distinguishes-the-two-retirement-branches
  (let* ((outs (fq468-outputs envs initst))
         (ports (fq468-final-rms-input-edge-fsm-output-map))
         (phase (fq468-terminal-layer-five-shell-pin 'phase-seen k outs)))
    (implies (and (fq468-g50-final-rms-input-live k envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen ports k outs) 0)
                  (equal (fq468-projection-tile-pin 'elapsed-seen ports k outs) 0)
                  (or (equal phase 1) (equal phase 11)))
             (equal (fq468-projection-tile-pin 'start-transfer ports k outs)
                    (if (equal phase 11) 1 0))))
  :hints (("Goal"
           :use ((:instance fq672-g50-rms-start-transfer-from-shell-phase
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-final-rms-input-live fq468-projection-tile-pin
                            fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin fq468-outputs
                            (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                            (:e fq468-final-rms-input-edge-fsm-output-map)
                            (:e fq468-final-rms-input-edge-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
