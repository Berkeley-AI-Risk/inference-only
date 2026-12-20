(in-package "SV")

(include-book "terminal-final-rms-result-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-rms-head-load" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm fq468-g50-final-rms-result-window-owns-the-vocabulary-head-load
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (schedule (fq468-final-rms-output-schedule clocks k outs))
         (captured (+ k (* 2 clocks)))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (exp-byte (loghead 8 exponent))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 load consumer outs)))
    (implies (and (natp clocks) (natp k) (natp wait)
                  (fq468-final-rms-output-window clocks k envs outs)
                  (fq468-final-rms-capturable-output-codes 256 0 frame)
                  (equal (fq468-final-rms-output-records clocks k outs)
                         (fq468-final-rms-output-reference 256 0 frame exponent))
                  (fq468-g50-final-rms-capture-position 0 exp-byte k outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs)
                  (fq468-g50-head-load-clock-window 256 load envs outs))
             (and (equal (fq468-final-rms-accepted-rows schedule) 256)
                  (fq468-g50-head-load-cursors 0 18 exp-byte load outs)
                  (fq468-g50-head-load-row-window 256 0 load frame envs outs)
                  (fq468-g50-head-load-cursors 256 20 exp-byte (+ 1024 load) outs)
                  (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 frame exp-byte)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-ordered-normalizer-results-form-the-shell-capture-window
                            (n clocks) (remaining 256) (row 0))
                 (:instance fq468-g50-final-rms-capture-owns-all-256-physical-head-writes
                            (schedule (fq468-final-rms-output-schedule
                                       clocks k (fsm-eval envs initst (g50-candidate-board-fsm))))
                            (exponent (loghead 8 exponent))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm
                               fq468-final-rms-output-window fq468-final-rms-output-schedule
                               fq468-final-rms-capturable-output-codes fq468-final-rms-output-records
                               fq468-final-rms-output-reference fq468-g50-final-rms-capture-position
                               fq468-g50-final-rms-capture-window fq468-final-rms-accepted-rows len
                               fq468-g50-final-rms-done-wait fq468-g50-final-rms-done-clock
                               fq468-g50-head-start-clock-pair fq468-g50-head-load-clock-window
                               fq468-g50-head-load-row-window fq468-g50-head-load-cursors
                               fq468-post-frame-input-records fq468-post-frame-reference-records loghead)
           :do-not-induct t))
  :rule-classes nil)
