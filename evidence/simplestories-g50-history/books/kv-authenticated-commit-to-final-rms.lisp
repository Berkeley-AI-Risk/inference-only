(in-package "SV")

(include-book "kv-authenticated-commit-to-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-commit-rms-start" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthm fq468-g50-six-authenticated-cache-commits-qualify-final-rms-at-the-replay-tail
  (let* ((outs (fq468-outputs envs initst))
         (published (fq468-kv-authenticated-commit-end calendar k))
         (check (+ published (* 2 wait))))
    (implies (and (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs)
                  (natp frame-end) (natp commit-wait)
                  (equal check (+ frame-end (* 2 commit-wait)))
                  (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs) (+ 1 position))
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 commit-wait) frame-end envs outs)
                  (fq468-terminal-tail-rms-input-controls check envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-captured-frame-start-clocks frame-end commit-wait envs outs))))
  :hints (("Goal"
           :use fq468-g50-six-modeled-cache-commits-supply-the-actual-shell-prefix-check
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-kv-authenticated-terminal-shell-window
                                        fq468-terminal-captured-frame-start-clocks
                                        fq468-terminal-tail-rms-input-controls))
           :do-not-induct t))
  :rule-classes nil)
