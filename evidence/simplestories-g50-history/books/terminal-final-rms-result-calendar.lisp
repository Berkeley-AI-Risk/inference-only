(in-package "SV")

(include-book "terminal-final-rms-control-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-rms-capture-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-final-rms-output-clock (k envs outs)
  (and (fq468-g50-head-shell-live-clock k envs outs)
       (lhprobe-constraintlist-overridemux-eval
        (fq468-final-rms-control-route-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (lhprobe-constraintlist-overridemux-eval
        (fq468-final-rms-result-route-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (equal (fq468-final-rms-control-route-pin 'phase-seen k outs) 14)
       (equal (fq468-final-rms-control-route-pin 'live-seen k outs) 1)
       (equal (fq468-final-rms-control-route-pin 'shell-ready k outs) 1)
       (unsigned-byte-p 1 (fq468-final-rms-control-route-pin 'shell-done-ready k outs))
       (unsigned-byte-p 1 (fq468-final-rms-control-route-pin 'model-valid k outs))
       (unsigned-byte-p 1 (fq468-final-rms-control-route-pin 'model-done k outs))
       (implies (equal (fq468-final-rms-control-route-pin 'model-valid k outs) 1)
                (and (unsigned-byte-p 10 (fq468-final-rms-result-route-pin 'normalizer-row k outs))
                     (unsigned-byte-p 16 (fq468-final-rms-result-route-pin 'normalizer-word k outs))
                     (unsigned-byte-p 8 (fq468-final-rms-result-route-pin 'normalizer-exponent k outs))
                     (unsigned-byte-p 1 (fq468-final-rms-result-route-pin 'normalizer-tail k outs))))))

(defund fq468-final-rms-output-offers-result (k outs)
  (equal (fq468-final-rms-control-route-pin 'model-valid k outs) 1))

(defund fq468-final-rms-output-record (k outs)
  (list (fq468-final-rms-result-route-pin 'normalizer-row k outs)
        (logext 16 (fq468-final-rms-result-route-pin 'normalizer-word k outs))
        (logext 8 (fq468-final-rms-result-route-pin 'normalizer-exponent k outs))
        (fq468-final-rms-result-route-pin 'normalizer-tail k outs)))

(local
 (defthm fq468-final-rms-output-clock-has-no-sample-overrides
   (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
            (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
   :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-shell-capture-follows-the-routed-normalizer-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (take (fq468-final-rms-output-offers-result k outs))
         (word (nth row frame))
         (record (list row word exponent (if (equal row 255) 1 0))))
    (implies (and (unsigned-byte-p 8 row)
                  (fq468-final-rms-output-clock k envs outs)
                  (implies take
                           (and (not (equal (loghead 16 word) 32768))
                                (equal (fq468-final-rms-output-record k outs) record))))
             (fq468-g50-final-rms-result-clock take row frame (loghead 8 exponent) k envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-normalizer-controls-reach-the-shell (base-cycle k))
                 (:instance fq468-final-rms-output-clock-has-no-sample-overrides
                            (samples (nthcdr k envs)))
                 (:instance fq468-g50-final-rms-routes-the-normalizer-result-payload-to-the-shell
                            (base-cycle k))
                 (:instance fq468-g50-final-rms-capture-observes-the-routed-valid-pins
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-final-rms-capture-observes-the-routed-result-payload
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-final-rms-output-clock fq468-final-rms-output-offers-result
                            fq468-final-rms-output-record fq468-g50-final-rms-result-clock
                            fq468-g50-final-rms-capture-pin fq468-final-rms-result-capture-pin
                            fq468-final-rms-control-route-pin fq468-final-rms-result-route-pin
                            fq468-projection-tile-pin fq468-g50-head-shell-live-clock
                            fq468-g50-head-shell-clock-environment)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            loghead logext lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-final-rms-output-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-final-rms-output-clock k envs outs)
         (implies (equal n 1) (fq468-final-rms-output-offers-result k outs))
         (fq468-final-rms-output-window (1- n) (+ 2 k) envs outs))))

(defun fq468-final-rms-output-records (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-final-rms-output-records (1- n) (+ 2 k) outs)))
      (if (fq468-final-rms-output-offers-result k outs)
          (cons (fq468-final-rms-output-record k outs) rest)
        rest))))

(defun fq468-final-rms-output-schedule (n k outs)
  (if (zp n)
      nil
    (cons (fq468-final-rms-output-offers-result k outs)
          (fq468-final-rms-output-schedule (1- n) (+ 2 k) outs))))

(defun fq468-final-rms-output-reference (n row frame exponent)
  (if (zp n)
      nil
    (cons (list row (nth row frame) exponent (if (equal row 255) 1 0))
          (fq468-final-rms-output-reference (1- n) (+ 1 row) frame exponent))))

(defun fq468-final-rms-capturable-output-codes (n row frame)
  (if (zp n)
      t
    (and (not (equal (loghead 16 (nth row frame)) 32768))
         (fq468-final-rms-capturable-output-codes (1- n) (+ 1 row) frame))))

(local
 (defthm fq468-final-rms-sole-output-reference
   (equal (fq468-final-rms-output-reference 1 row frame exponent)
          (list (list row (nth row frame) exponent (if (equal row 255) 1 0))))
   :hints (("Goal"
            :expand ((fq468-final-rms-output-reference 1 row frame exponent)
                     (fq468-final-rms-output-reference 0 (+ 1 row) frame exponent))
            :in-theory (disable nth)))))

(local
 (defthm fq468-final-rms-sole-output-code
   (equal (fq468-final-rms-capturable-output-codes 1 row frame)
          (not (equal (loghead 16 (nth row frame)) 32768)))
   :hints (("Goal"
            :expand ((fq468-final-rms-capturable-output-codes 1 row frame)
                     (fq468-final-rms-capturable-output-codes 0 (+ 1 row) frame))
            :in-theory (disable nth loghead)))))

(local
 (defthm fq468-final-rms-nonempty-output-window-has-a-result
   (implies (and (posp n) (fq468-final-rms-output-window n k envs outs))
            (consp (fq468-final-rms-output-records n k outs)))
   :hints (("Goal"
            :induct (fq468-final-rms-output-window n k envs outs)
            :in-theory (disable fq468-final-rms-output-clock fq468-final-rms-output-offers-result
                                fq468-final-rms-output-record)))
   :rule-classes nil))

(local
 (defun fq468-final-rms-output-order-induct (n remaining row k outs)
   (if (zp n)
       (list remaining row k)
     (if (fq468-final-rms-output-offers-result k outs)
         (fq468-final-rms-output-order-induct (1- n) (1- remaining) (+ 1 row) (+ 2 k) outs)
       (fq468-final-rms-output-order-induct (1- n) remaining row (+ 2 k) outs)))))

(defthm fq468-g50-final-rms-ordered-normalizer-results-form-the-shell-capture-window
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (results (fq468-final-rms-output-records n k outs))
         (schedule (fq468-final-rms-output-schedule n k outs)))
    (implies (and (natp n) (natp k) (natp row) (natp remaining)
                  (<= (+ row remaining) 256)
                  (fq468-final-rms-output-window n k envs outs)
                  (fq468-final-rms-capturable-output-codes remaining row frame)
                  (equal results (fq468-final-rms-output-reference remaining row frame exponent)))
             (and (fq468-g50-final-rms-capture-window schedule row frame (loghead 8 exponent)
                                                     k envs outs)
                  (equal (fq468-final-rms-accepted-rows schedule) remaining)
                  (equal (len schedule) n))))
  :hints (("Goal"
           :induct (fq468-final-rms-output-order-induct
                    n remaining row k (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm
                               fq468-final-rms-output-clock fq468-final-rms-output-offers-result
                               fq468-final-rms-output-record fq468-g50-final-rms-result-clock
                               loghead nth)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/3"
           :use (fq468-g50-final-rms-shell-capture-follows-the-routed-normalizer-clock
                 (:instance fq468-final-rms-nonempty-output-window-has-a-result
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (enable unsigned-byte-p integer-range-p)
           :expand ((:free (outs) (fq468-final-rms-output-window n k envs outs))
                    (fq468-final-rms-output-reference remaining row frame exponent)
                    (fq468-final-rms-capturable-output-codes remaining row frame))
           :cases ((zp remaining))
           :do-not-induct t)
          ("Subgoal *1/2"
           :use (fq468-g50-final-rms-shell-capture-follows-the-routed-normalizer-clock
                 (:instance fq468-final-rms-nonempty-output-window-has-a-result
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (enable unsigned-byte-p integer-range-p)
           :expand ((:free (outs) (fq468-final-rms-output-window n k envs outs))
                    (fq468-final-rms-output-reference remaining row frame exponent)
                    (fq468-final-rms-capturable-output-codes remaining row frame))
           :cases ((zp remaining))
           :do-not-induct t))
  :rule-classes nil)
