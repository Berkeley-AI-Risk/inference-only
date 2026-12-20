(in-package "SV")

(include-book "terminal-layer-five-commit-to-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-modeled-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-terminal-tail-rms-input-controls (check envs outs)
  (let* ((start (+ 2 check))
         (capture (+ 2 start))
         (scan (+ 1024 capture))
         (prep (+ 1024 scan))
         (ports (fq468-final-rms-input-edge-fsm-output-map)))
    (and (fq468-g50-final-rms-input-live start envs outs)
         (equal (fq468-projection-tile-pin 'phase-seen ports start outs) 0)
         (equal (fq468-projection-tile-pin 'elapsed-seen ports start outs) 0)
         (fq468-g50-final-rms-input-window 256 capture envs outs)
         (fq468-g50-final-rms-scale-window 256 capture envs outs)
         (frsqs-window 256 scan envs outs) (fqrj-service prep envs outs) (fqrf-idle prep outs))))

(defthm fq468-g50-last-layer-cache-commit-qualifies-final-rms-at-the-replay-tail
  (let* ((outs (fq468-outputs envs initst))
         (published (+ 2 k))
         (check (+ published (* 2 wait)))
         (count (+ 1 position)))
    (implies (and (natp k) (natp wait) (natp frame-end) (natp commit-wait)
                  (equal check (+ frame-end (* 2 commit-wait)))
                  (unsigned-byte-p 11 position)
                  (fq468-terminal-prefixes-match 5 (fq468-terminal-prefix-pin 'prefixes-seen k outs) count)
                  (fq468-terminal-prefix-link-clock k envs outs)
                  (fq468-terminal-prefix-link-clock published envs outs)
                  (fq468-terminal-prefix-link-clock check envs outs)
                  (fq468-terminal-layer-five-kv-acceptance-clock position k envs outs)
                  (fq468-terminal-layer-five-datapath-commit-clock position k envs outs)
                  (fq468-terminal-idle-cache-prefix-window wait published envs outs)
                  (fq468-terminal-shell-commit-writeback-clock check envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'position-seen check outs) position)
                  (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs) count)
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 commit-wait) frame-end envs outs)
                  (fq468-terminal-tail-rms-input-controls check envs outs))
             (fq468-terminal-captured-frame-start-clocks frame-end commit-wait envs outs)))
  :hints (("Goal"
           :use fq468-g50-last-layer-commit-retains-all-six-prefixes-through-the-shell-check
           :in-theory (union-theories (theory 'minimal-theory)
                                     '(fq468-terminal-captured-frame-start-clocks
                                       fq468-terminal-tail-rms-input-controls))
           :do-not-induct t))
  :rule-classes nil)
