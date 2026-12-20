(in-package "SV")

(include-book "terminal-final-rms-model-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-rms-head-selector-start" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-reference-exponent" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm fq468-g50-final-rms-modeled-frame-opens-an-empty-vocabulary-selector
  (let* ((outs (fq468-outputs envs initst))
         (output (+ 2 start (* 2 input-clocks)))
         (normalized (acl2::fq468-final-rms-reference frame image))
         (exponent (car normalized))
         (exp-byte (loghead 8 exponent))
         (captured (+ output (* 2 output-clocks)))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (shell (fq468-head-start-shell-fsm-output-map)))
    (implies (and (fq468-g50-final-rms-complete-normalizer-window
                   prep frame image ages start input-clocks output-clocks envs outs)
                  (natp wait)
                  (fq468-g50-final-rms-capture-position 0 exp-byte output outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs))
             (and (fq468-g50-head-selector-starts-at-row-zero load outs)
                  (equal (logext 8 (fq468-projection-tile-pin 'exp-seen shell head outs))
                         exponent)
                  (signed-byte-p 8 exponent)
                  (<= -32 exponent))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-normalizer-retires-the-modeled-frame
                 acl2::fq468-final-rms-model-exponent-fits-the-signed-head-input
                 fq468-final-rms-model-normalized-frame-has-256-legal-output-codes
                 (:instance bitops::cancel-loghead-under-logext
                            (bitops::m 8) (bitops::n 8)
                            (bitops::x (car (acl2::fq468-final-rms-reference frame image))))
                 (:instance acl2::logext-identity
                            (acl2::size 8) (acl2::i (car (acl2::fq468-final-rms-reference frame image))))
                 (:instance fq468-g50-final-rms-ordered-normalizer-results-form-the-shell-capture-window
                            (n output-clocks) (remaining 256) (row 0) (k (+ 2 start (* 2 input-clocks)))
                            (frame (cdr (acl2::fq468-final-rms-reference frame image)))
                            (exponent (car (acl2::fq468-final-rms-reference frame image))))
                 (:instance fq468-g50-final-rms-capture-starts-the-vocabulary-selector-with-no-incumbent
                            (k (+ 2 start (* 2 input-clocks)))
                            (schedule (fq468-final-rms-output-schedule
                                       output-clocks (+ 2 start (* 2 input-clocks))
                                       (fq468-outputs envs initst)))
                            (frame (cdr (acl2::fq468-final-rms-reference frame image)))
                            (exponent (loghead 8 (car (acl2::fq468-final-rms-reference frame image))))))
           :in-theory (e/d (fq468-outputs fq468-g50-final-rms-complete-normalizer-window
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-normalizer-windows)
                           (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin len loghead logext
                            acl2::logext-identity bitops::cancel-loghead-under-logext
                            acl2::fq468-final-rms-reference acl2::rp-capturable-mantissas
                            acl2::ssv-isqrt acl2::ssv-rms-radicand fqdf-p fq468-final-rms-pack-vector-prefix
                            fq468-g50-final-rms-ordered-lane-clocks fq468-g50-final-rms-offer-calendar
                            qfh-accepted-start qfh-physical-window qfn-state-at
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-input-calendar
                            fq468-final-rms-normalizer-drain-window fq468-final-rms-output-window
                            fq468-final-rms-output-records fq468-final-rms-output-reference
                            fq468-final-rms-output-schedule fq468-final-rms-capturable-output-codes
                            fq468-g50-final-rms-capture-position fq468-g50-final-rms-capture-window
                            fq468-final-rms-accepted-rows fq468-g50-final-rms-done-wait
                            fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair
                            fq468-g50-head-selector-starts-at-row-zero))
           :do-not-induct t))
  :rule-classes nil)
