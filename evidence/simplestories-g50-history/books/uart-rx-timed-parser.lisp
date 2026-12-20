(in-package "SV")

(include-book "uart-rx-event-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-request-byte-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-uart-timed-request-duration (bytes gaps)
  (if (endp bytes)
      0
    (+ 1 (nfix (car gaps)) (fq468-uart-timed-request-duration (cdr bytes) (cdr gaps)))))

(defun fq468-uart-timed-request-events (bytes gaps tick)
  (if (endp bytes)
      nil
    (let ((receive (+ 1 tick (nfix (car gaps)))))
      (cons (cons receive (car bytes))
            (fq468-uart-timed-request-events (cdr bytes) (cdr gaps) receive)))))

(defund fq468-uart-parser-receive-enabled (k envs outs)
  (let ((phase (fq468-uart-request-prefix-pin 'phase-seen k outs)))
    (and (fq468-uart-request-prefix-live-clock k envs outs)
         (or (equal phase 0)
             (and (equal phase 2)
                  (equal (fq468-uart-request-prefix-pin 'pending-seen k outs) 0)
                  (equal (fq468-uart-request-prefix-pin 'result-seen k outs) 0))))))

(defun fq468-uart-timed-parser-controls (bytes gaps prior envs outs)
  (if (endp bytes)
      t
    (let* ((gap (car gaps))
           (receive (+ prior (* 2 (+ 1 gap)))))
      (and (natp gap)
           (fq468-uart-parser-live-window gap (+ 2 prior) envs outs)
           (fq468-uart-parser-receive-enabled receive envs outs)
           (fq468-uart-timed-parser-controls (cdr bytes) (cdr gaps) receive envs outs)))))

(local
 (defthm fq468-uart-timed-request-duration-is-natural
   (natp (fq468-uart-timed-request-duration bytes gaps))
   :rule-classes :type-prescription))

(local
 (defthm fq468-uart-timed-request-events-start-after-their-origin
   (implies (integerp tick)
            (equal (fq468-uart-rx-events-after tick (fq468-uart-timed-request-events bytes gaps tick))
                   (fq468-uart-timed-request-events bytes gaps tick)))
   :hints (("Goal"
            :expand ((fq468-uart-timed-request-events bytes gaps tick))
            :do-not-induct t))))

(local
 (defthm fq468-uart-no-observed-events-qualify-the-following-parser-gap
   (implies (and (fq468-uart-parser-live-window n (+ 2 prior) envs outs)
                 (not (fq468-uart-rx-observed-byte-events n prior tick outs))
                 (acl2-numberp prior))
            (fq468-uart-request-gap-clocks n (+ 2 prior) envs outs))
   :hints (("Goal" :induct (fq468-uart-rx-observed-byte-events n prior tick outs)
            :in-theory (disable (tau-system) fq468-uart-request-prefix-live-clock
                                fq468-uart-request-prefix-pin fq468-uart-rx-state-at nth)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/3"
            :use ((:instance fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
                    (k (+ 2 prior))))
            :in-theory (e/d (fq468-uart-request-prefix-live-clock unsigned-byte-p integer-range-p)
                            ((tau-system) fq468-uart-request-prefix-pin fq468-uart-rx-state-at nth))))
   :rule-classes nil))

(local
 (defthm fq468-uart-timed-parser-accepts-the-observed-byte-at-the-calendar-clock
   (let ((receive (+ prior (* 2 offset))))
     (implies (and (natp n) (natp prior) (integerp tick) (posp offset) (<= offset n)
                   (equal (assoc-equal (+ tick offset)
                            (fq468-uart-rx-observed-byte-events n prior tick outs))
                          (cons (+ tick offset) byte))
                   (fq468-uart-parser-receive-enabled receive envs outs))
              (fq468-uart-request-accepts-byte-clock byte receive envs outs)))
   :hints (("Goal"
            :use ((:instance fq468-g50-the-observed-uart-byte-at-an-offset-is-the-one-the-parser-sees
                    (k prior)))
            :in-theory (union-theories (theory 'minimal-theory)
                          '(fq468-uart-parser-receive-enabled fq468-uart-request-accepts-byte-clock))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-uart-timed-parser-induction (bytes gaps prior tick)
   (if (endp bytes)
       (+ prior tick)
     (let ((delta (+ 1 (nfix (car gaps)))))
       (fq468-uart-timed-parser-induction (cdr bytes) (cdr gaps)
         (+ prior (* 2 delta)) (+ tick delta))))))

(defthm fq468-g50-observed-uart-calendar-qualifies-the-sampled-request-byte-clocks
  (implies (and (natp prior) (integerp tick)
                (fq468-uart-timed-parser-controls bytes gaps prior envs outs)
                (equal (fq468-uart-rx-observed-byte-events
                         (fq468-uart-timed-request-duration bytes gaps) prior tick outs)
                       (fq468-uart-timed-request-events bytes gaps tick)))
           (fq468-uart-request-byte-prefix-clocks bytes gaps (+ 2 prior) envs outs))
  :hints (("Goal" :induct (fq468-uart-timed-parser-induction bytes gaps prior tick)
           :in-theory (disable (tau-system) fq468-uart-rx-observed-byte-events
                               fq468-uart-parser-live-window fq468-uart-parser-receive-enabled
                               fq468-uart-request-accepts-byte-clock fq468-uart-request-gap-clocks
                               fq468-uart-timed-parser-controls fq468-uart-timed-request-duration
                               fq468-uart-timed-request-events fq468-uart-request-byte-prefix-clocks)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((fq468-uart-request-byte-prefix-clocks bytes gaps (+ 2 prior) envs outs)))
          ("Subgoal *1/2"
           :expand ((fq468-uart-timed-parser-controls bytes gaps prior envs outs)
                    (fq468-uart-timed-request-duration bytes gaps)
                    (fq468-uart-timed-request-events bytes gaps tick)
                    (fq468-uart-request-byte-prefix-clocks bytes gaps (+ 2 prior) envs outs))
           :use ((:instance fq468-g50-observed-uart-events-through-a-cut-match-the-shorter-sampled-window
                   (n (fq468-uart-timed-request-duration bytes gaps)) (left (car gaps)) (k prior))
                 (:instance fq468-g50-observed-uart-events-after-a-cut-match-the-remaining-sampled-window
                   (n (fq468-uart-timed-request-duration bytes gaps)) (left (+ 1 (car gaps))) (k prior))
                 (:instance fq468-uart-no-observed-events-qualify-the-following-parser-gap
                   (n (car gaps)))
                 (:instance fq468-uart-timed-parser-accepts-the-observed-byte-at-the-calendar-clock
                   (n (fq468-uart-timed-request-duration bytes gaps)) (offset (+ 1 (car gaps)))
                   (byte (car bytes))))
           :do-not-induct t))
  :rule-classes nil)
