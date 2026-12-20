(in-package "SV")

(include-book "terminal-final-rms-child-capture-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-rms-capture-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-final-rms-child-capture-window (schedule row k envs outs)
  (if (atom schedule)
      t
    (and (< row 256)
         (fq468-final-rms-child-capture-clock (car schedule) row k envs outs)
         (fq468-final-rms-child-capture-window (cdr schedule)
                                             (+ row (if (car schedule) 1 0))
                                             (+ 2 k) envs outs))))

(defun fq468-final-rms-scheduled-acceptance-clocks (schedule k)
  (if (atom schedule)
      nil
    (let ((tail (fq468-final-rms-scheduled-acceptance-clocks (cdr schedule) (+ 2 k))))
      (if (car schedule) (cons k tail) tail))))

(defthm fq468-g50-final-rms-child-capture-derives-the-accepted-input-calendar
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (n (len schedule))
         (next-row (+ row (fq468-final-rms-accepted-rows schedule)))
         (end (+ k (* 2 n))))
    (implies (and (natp k)
                  (fq468-final-rms-child-capture-position row k outs)
                  (fq468-final-rms-child-capture-window schedule row k envs outs))
             (and (fq468-final-rms-child-capture-position next-row end outs)
                  (equal (fq468-final-rms-normalizer-input-calendar n k outs)
                         (fq468-final-rms-scheduled-acceptance-clocks schedule k)))))
  :hints (("Goal"
           :induct (fq468-final-rms-child-capture-window
                    schedule row k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-final-rms-child-capture-position
                               fq468-final-rms-child-capture-clock fq468-final-rms-normalizer-takes-input)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-final-rms-child-capture-advances-only-on-its-ordered-input
                            (take (car schedule))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :in-theory (enable fq468-final-rms-child-capture-position)
           :do-not-induct t))
  :rule-classes nil)
