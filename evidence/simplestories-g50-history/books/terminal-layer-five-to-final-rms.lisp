(in-package "SV")

(include-book "terminal-layer-five-capture-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-shell-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-root-to-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-terminal-layer-five-capture-hold-window-includes-each-prefix
  (implies (and (natp n) (natp later)
                (fq468-terminal-layer-five-capture-hold-window (+ n later) k envs outs))
           (fq468-terminal-layer-five-capture-hold-window n k envs outs))
  :hints (("Goal"
           :induct (fq468-terminal-layer-five-capture-hold-window n k envs outs)
           :expand ((fq468-terminal-layer-five-capture-hold-window (+ n later) k envs outs))
           :in-theory (disable (tau-system) fq468-terminal-layer-five-capture-hold-clock)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-final-rms-observes-the-terminal-shell-phase-and-captured-exponent
  (let ((edge (fq468-final-rms-input-edge-fsm-output-map)))
    (and (equal (fq468-projection-tile-pin 'shell-seen edge k outs)
                (fq468-terminal-layer-five-shell-pin 'phase-seen k outs))
         (equal (fq468-projection-tile-pin 'hidden-seen edge k outs)
                (fq468-terminal-layer-five-shell-pin 'hidden-seen k outs))
         (equal (fq468-projection-tile-pin 'exp-seen edge k outs)
                (fq468-terminal-layer-five-shell-pin 'code-seen k outs))))
  :hints (("Goal"
           :in-theory (enable fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin fq468-projection-tile-pin
                              (:e fq468-final-rms-input-edge-fsm-output-map)
                              (:e fq468-terminal-layer-five-shell-ports-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-committed-layer-five-capture-supplies-the-final-rms-source-window
  (let* ((outs (fq468-outputs envs initst))
         (commit (+ frame-end (* 2 wait)))
         (start (+ 2 commit))
         (capture (+ 2 start))
         (scan (+ 1024 capture))
         (prep (+ 1024 scan))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (position (fq468-terminal-layer-five-shell-pin 'position-seen commit outs)))
    (implies (and (natp frame-end) (natp wait)
                  (unsigned-byte-p 8 code) (signed-byte-p 6 (logext 8 code))
                  (acl2::rp-capturable-mantissas frame) (true-listp frame) (equal (len frame) 256)
                  (fq468-g50-layer-five-resident-frame 256 frame-end frame outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'code-seen frame-end outs) code)
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 wait) frame-end envs outs)
                  (fq468-terminal-shell-commit-writeback-clock commit envs outs)
                  (fq468-terminal-prefixes-match 6 (fq468-terminal-prefix-pin 'prefixes-seen commit outs)
                                                 (+ 1 position))
                  (equal (fq468-terminal-layer-five-shell-pin 'tape-seen commit outs) (+ 1 position))
                  (fq468-g50-final-rms-input-live start envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen edge start outs) 0)
                  (equal (fq468-projection-tile-pin 'elapsed-seen edge start outs) 0)
                  (fq468-g50-final-rms-input-window 256 capture envs outs)
                  (fq468-g50-final-rms-scale-window 256 capture envs outs)
                  (frsqs-window 256 scan envs outs)
                  (fqrj-service prep envs outs) (fqrf-idle prep outs))
             (and (fq468-g50-final-rms-layer-five-source-window start frame envs outs)
                  (equal (fq468-projection-tile-pin 'exp-seen edge start outs) code))))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-uses-the-six-committed-prefixes-to-replay-or-start-final-rms
                   (k (+ frame-end (* 2 wait))))
                 (:instance fq468-terminal-layer-five-capture-hold-window-includes-each-prefix
                   (n (+ 1 wait)) (later 1) (k frame-end) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-layer-five-capture-retains-the-frame-and-code-through-the-terminal-commit
                   (n (+ 1 wait)) (k frame-end))
                 (:instance fq468-g50-layer-five-capture-retains-the-frame-and-code-through-the-terminal-commit
                   (n (+ 2 wait)) (k frame-end))
                 (:instance fq468-final-rms-observes-the-terminal-shell-phase-and-captured-exponent
                   (k (+ 2 (+ frame-end (* 2 wait)))) (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq468-g50-final-rms-layer-five-source-window)
                ((tau-system) fq468-outputs fq468-terminal-layer-five-capture-hold-window
                 fq468-terminal-shell-commit-writeback-clock fq468-terminal-layer-five-shell-pin
                 fq468-terminal-prefix-pin fq468-terminal-prefixes-match (:e fq468-terminal-prefixes-match)
                 fq468-g50-layer-five-resident-frame (:e fq468-g50-layer-five-resident-frame)
                 fq468-g50-final-rms-input-live fq468-projection-tile-pin fq468-g50-final-rms-input-window
                 fq468-g50-final-rms-scale-window frsqs-window fqrj-service fqrf-idle
                 acl2::rp-capturable-mantissas logext unsigned-byte-p signed-byte-p))
           :do-not-induct t))
  :rule-classes nil)
