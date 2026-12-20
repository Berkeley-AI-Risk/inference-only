(in-package "SV")

(include-book "step-tape-phase-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Reset and CLEAR qualify a sampled low/rising/low edge. A reset already
; seen at the after sample excludes that edge. The head-terminal edge
; that performs state-21 work is excluded. The edge entering 21 may
; supply the final pre-publication count.
(defund fq661-step-exit-reason (k outs)
  (cond ((equal (fq661-step-phase-pin 'reset-low-seen k outs) 0) :reset)
        ((equal (fq661-step-phase-pin 'clear-low-seen k outs) 1) :clear)
        ((equal (fq661-step-phase-pin 'phase-seen k outs) 21) :head-terminal)
        ((equal (fq661-step-phase-pin 'fail-seen k outs) 1) :failure)
        ((equal (fq661-step-phase-pin 'reset-rise-seen (+ 1 k) outs) 0) :reset)
        ((equal (fq661-step-phase-pin 'clear-rise-seen (+ 1 k) outs) 1) :clear)
        ((equal (fq661-step-phase-pin 'reset-after-seen (+ 2 k) outs) 0) :reset)
        ((or (not (fq661-step-released-p k outs))
             (not (fq661-step-clear-low-p k outs)))
         :unqualified)
        (t nil)))

(defun fq661-step-interval-length (horizon k outs)
  (if (or (zp horizon) (fq661-step-exit-reason k outs))
      0
    (+ 1 (fq661-step-interval-length (1- horizon) (+ 2 k) outs))))

(defund fq661-step-interval-end (horizon k outs)
  (+ k (* 2 (fq661-step-interval-length horizon k outs))))

(defund fq661-step-interval-stop (horizon k outs)
  (if (equal (fq661-step-interval-length horizon k outs) (nfix horizon))
      :horizon
    (fq661-step-exit-reason (fq661-step-interval-end horizon k outs) outs)))

(defun fq661-step-prefix-qualified-p (horizon k envs outs)
  (if (zp horizon)
      t
    (let ((exit (fq661-step-exit-reason k outs)))
      (if exit
          (not (equal exit :unqualified))
        (and (fq661-step-phase-clock-p k envs outs)
             (fq468-shell-live-tape-clock k envs outs)
             (fq661-step-prefix-qualified-p (1- horizon) (+ 2 k) envs outs))))))

(defun fq661-step-no-tape-write-p (clocks k outs)
  (if (zp clocks)
      t
    (and (equal (fq468-shell-tape-count-pin 'append k outs) 0)
         (equal (fq468-shell-tape-count-pin 'generated k outs) 0)
         (fq661-step-no-tape-write-p (1- clocks) (+ 2 k) outs))))

(defund fq661-shell-admitted-step-clock-p (k envs outs)
  (let ((tape (fq468-shell-prefix-pin 'tape-seen k outs))
        (committed (fq468-shell-prefix-pin 'committed-seen k outs))
        (prefixes (fq468-shell-prefix-pin 'prefixes-seen k outs))
        (token (fq468-shell-prefix-pin 'token-seen k outs))
        (hidden (fq468-shell-prefix-pin 'hidden-seen k outs)))
    (and (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-shell-prefix-pin 'reset-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'clear-rise-seen (+ 1 k) outs) 0)
         (equal (fq468-shell-prefix-pin 'phase-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'owner-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'locked-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'fail-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'upstream-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'child-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'lock-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'watchdog-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'private-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'append-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'step-seen k outs) 1)
         (unsigned-byte-p 12 token) (< token 4019)
         (unsigned-byte-p 12 tape) (unsigned-byte-p 12 committed)
         (< 0 tape) (<= committed tape) (<= tape 2048)
         (unsigned-byte-p 1 hidden)
         (or (< committed tape) (equal hidden 1))
         (unsigned-byte-p 12 (fq468-shell-prefix-pin 'position-seen k outs))
         (unsigned-byte-p 72 prefixes) (fq468-terminal-prefixes-match 6 prefixes committed))))

(defthm fq661-the-existing-replay-step-clock-is-an-admitted-step-clock
  (implies (fq468-shell-prefix-replay-step-clock k envs outs)
           (fq661-shell-admitted-step-clock-p k envs outs))
  :hints (("Goal" :in-theory (enable fq468-shell-prefix-replay-step-clock
                                    fq661-shell-admitted-step-clock-p))))

(defthm fq661-g50-an-admitted-step-enters-the-pipeline-with-the-entry-count
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 step))
         (count (fq468-shell-prefix-pin 'tape-seen step outs))
         (committed (fq468-shell-prefix-pin 'committed-seen step outs)))
    (implies (fq661-shell-admitted-step-clock-p step envs outs)
             (and (equal (fq661-step-phase-pin 'phase-seen after outs)
                         (if (< committed count) 1 11))
                  (equal (fq468-shell-prefix-pin 'step-take step outs) 1)
                  (equal (fq468-shell-prefix-pin 'next-tape after outs)
                         (fq468-shell-prefix-pin 'tape-seen step outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                    (base-cycle step) (base-cycle+1 (+ 1 step)) (base-cycle+2 (+ 2 step)))
                 (:instance fq661-step-phase-probes-name-the-same-state
                    (k (+ 2 step)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq661-shell-admitted-step-clock-p fq468-shell-prefix-pin
                            fq468-clock fq468-outputs
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-shell-prefix-admission-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-terminal-prefixes-match
                            (:e fq468-terminal-prefixes-match)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq661-no-exit-supplies-release-and-excludes-terminal-or-failure
   (implies (not (fq661-step-exit-reason k outs))
            (and (fq661-step-released-p k outs)
                 (fq661-step-clear-low-p k outs)
                 (not (equal (fq661-step-phase-pin 'phase-seen k outs) 21))
                 (not (equal (fq661-step-phase-pin 'fail-seen k outs) 1))))
   :hints (("Goal" :in-theory (enable fq661-step-exit-reason)))))

(local
 (defthm fq661-continued-pipeline-sets-the-same-tape-state
   (let* ((outs (fq468-outputs envs initst))
          (phase (fq661-step-phase-pin 'phase-seen k outs)))
     (implies (and (or (fq661-step-busy-phase-p phase)
                       (equal phase 21)
                       (equal (fq661-step-phase-pin 'fail-seen k outs) 1))
                   (not (fq661-step-exit-reason k outs))
                   (fq661-step-phase-clock-p k envs outs)
                   (fq468-shell-live-tape-clock k envs outs))
              (and (<= 1 (fq468-shell-tape-count-pin 'phase-seen k outs))
                   (<= (fq468-shell-tape-count-pin 'phase-seen k outs) 20)
                   (equal (fq468-shell-tape-count-pin 'append k outs) 0)
                   (equal (fq468-shell-tape-count-pin 'generated k outs) 0)
                   (or (fq661-step-busy-phase-p (fq661-step-phase-pin 'phase-seen (+ 2 k) outs))
                       (equal (fq661-step-phase-pin 'phase-seen (+ 2 k) outs) 21)
                       (equal (fq661-step-phase-pin 'fail-seen (+ 2 k) outs) 1)))))
   :hints (("Goal" :use (fq661-g50-the-sampled-step-phase-continues-or-reaches-an-exit
                         fq565-g50-the-live-shell-pipeline-holds-its-tape-count
                         (:instance fq661-step-phase-probes-name-the-same-state
                             (outs (fq468-outputs envs initst))))
                    :in-theory (enable fq661-step-busy-phase-p)
                    :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq661-qualified-prefix-derives-the-old-window-and-closes-both-writes
   (let* ((outs (fq468-outputs envs initst))
          (phase (fq661-step-phase-pin 'phase-seen k outs))
          (clocks (fq661-step-interval-length horizon k outs)))
     (implies (and (or (fq661-step-busy-phase-p phase)
                       (equal phase 21)
                       (equal (fq661-step-phase-pin 'fail-seen k outs) 1))
                   (fq661-step-prefix-qualified-p horizon k envs outs))
              (and (fq565-shell-live-pipeline-window clocks k envs outs)
                   (fq661-step-no-tape-write-p clocks k outs))))
   :hints (("Goal"
            :induct (fq661-step-interval-length horizon k (fq468-outputs envs initst))
            :in-theory (disable (tau-system) fq468-outputs)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/1"
            :use fq661-continued-pipeline-sets-the-same-tape-state
            :do-not-induct t)
           ("Subgoal *1/2"
            :use fq661-continued-pipeline-sets-the-same-tape-state
            :do-not-induct t)
           ("Subgoal *1/3"
            :use fq661-continued-pipeline-sets-the-same-tape-state
            :do-not-induct t))
   :rule-classes nil))

(defthm fq661-step-cut-is-bounded
  (<= (fq661-step-interval-length horizon k outs) (nfix horizon))
  :hints (("Goal" :induct (fq661-step-interval-length horizon k outs)))
  :rule-classes :linear)

(defthm fq661-interval-length-is-natural
  (natp (fq661-step-interval-length horizon k outs))
  :rule-classes :type-prescription)

(defthm fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (clocks (fq661-step-interval-length horizon start outs))
         (end (fq661-step-interval-end horizon start outs)))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq661-shell-admitted-step-clock-p step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs))
             (and (fq565-shell-live-pipeline-window clocks start envs outs)
                  (fq661-step-no-tape-write-p clocks start outs)
                  (equal (fq468-shell-tape-count-pin 'count-seen end outs)
                         (fq468-shell-tape-count-pin 'count-seen start outs)))))
  :hints (("Goal"
           :use (fq661-g50-an-admitted-step-enters-the-pipeline-with-the-entry-count
                 (:instance fq661-qualified-prefix-derives-the-old-window-and-closes-both-writes
                            (k (+ 2 step)))
                 (:instance fq565-g50-the-live-shell-pipeline-retains-the-entry-tape-count
                            (n (fq661-step-interval-length horizon (+ 2 step) (fq468-outputs envs initst)))
                            (k (+ 2 step))))
           :in-theory (e/d (fq661-step-interval-end fq661-step-busy-phase-p)
                           ((tau-system) fq468-outputs fq661-step-interval-length
                            fq565-shell-live-pipeline-window fq661-step-no-tape-write-p
                            fq661-step-prefix-qualified-p))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defun fq661-compare-step-prefixes (short long k outs)
   (if (or (zp short) (zp long) (fq661-step-exit-reason k outs))
       nil
     (fq661-compare-step-prefixes (1- short) (1- long) (+ 2 k) outs))))

(defthm fq661-any-index-in-the-step-interval-has-a-qualified-shorter-cut
  (implies (and (natp offset)
                (<= offset (fq661-step-interval-length horizon k outs))
                (fq661-step-prefix-qualified-p horizon k envs outs))
           (and (equal (fq661-step-interval-length offset k outs) offset)
                (fq661-step-prefix-qualified-p offset k envs outs)))
  :hints (("Goal"
           :induct (fq661-compare-step-prefixes offset horizon k outs)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
