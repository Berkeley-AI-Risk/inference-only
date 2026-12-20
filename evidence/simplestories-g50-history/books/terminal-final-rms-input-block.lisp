(in-package "SV")

(include-book "terminal-final-rms-child-schedule" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-lane-quiet" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-final-rms-child-capture-controls (k envs outs)
  (and (fq468-final-rms-input-schedule-clock k envs outs)
       (qfn-physical-clock k envs outs)
       (qfn-regs-ok-at k outs) (qfn-signals-ok-at k envs outs) (qfn-range-at k outs)
       (equal (qfn-i-reset-n-at k outs) 1)
       (equal (qfn-h-clear-at k outs) 0)
       (equal (qfn-h-upfault-at k outs) 0)
       (equal (qfn-h-startv-at k outs) 0)
       (< (qfn-cycles-at k outs) 1999999)))

(defun fq468-final-rms-child-capture-control-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-final-rms-child-capture-controls k envs outs)
         (fq468-final-rms-child-capture-control-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-final-rms-child-capture-position-has-a-natural-row
   (implies (fq468-final-rms-child-capture-position row k outs)
            (natp row))
   :hints (("Goal" :in-theory (enable fq468-final-rms-child-capture-position)))
   :rule-classes :forward-chaining))

(local
 (defthm fq468-final-rms-closed-controller-preserves-the-pending-child-row
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (natp k) (< row 256)
                   (fq468-final-rms-child-capture-position row k outs)
                   (fq468-final-rms-child-capture-controls k envs outs)
                   (not (fq468-final-rms-controller-offers-input k outs)))
              (and (fq468-final-rms-child-capture-clock nil row k envs outs)
                   (fq468-final-rms-child-capture-position row (+ 2 k) outs))))
   :hints (("Goal"
            :use (fq468-g50-final-rms-live-child-capture-is-ready-for-its-input
                  fq468-g50-final-rms-accepts-a-raw-input-on-each-qualified-controller-offer
                  (:instance fq468-g50-final-rms-child-capture-advances-only-on-its-ordered-input
                             (take nil)))
            :in-theory (e/d (fq468-final-rms-child-capture-controls fq468-final-rms-child-capture-clock
                             fq468-final-rms-child-capture-position fq468-final-rms-child-capture-live
                             fq468-final-rms-normalizer-takes-input qfn-signals-ok-at
                             unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm fq468-final-rms-input-schedule-clock
                             fq468-final-rms-controller-offers-input qfn-physical-clock
                             qfn-regs-ok-at qfn-range-at))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-quiet-controller-window-holds-the-child-at-one-row
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (natp k) (< row 256)
                  (fq468-final-rms-child-capture-position row k outs)
                  (fq468-final-rms-child-capture-control-window n k envs outs)
                  (fq468-final-rms-controller-quiet-window n k outs))
             (and (fq468-final-rms-child-capture-position row (+ k (* 2 n)) outs)
                  (fq468-final-rms-child-capture-window
                   (acl2::ssv-repeat n nil) row k envs outs))))
  :hints (("Goal"
           :induct (fq468-final-rms-child-capture-control-window
                    n k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (e/d (acl2::ssv-repeat)
                           (fsm-eval g50-candidate-board-fsm fq468-final-rms-child-capture-position
                            fq468-final-rms-child-capture-controls fq468-final-rms-child-capture-clock
                            fq468-final-rms-controller-offers-input))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-final-rms-closed-controller-preserves-the-pending-child-row
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-normalizer-input-flags-are-the-raw-lane-flags
   (and (equal (qfn-h-inv-at k outs) (fq468-final-rms-raw-input-pin 'input-valid k outs))
        (equal (qfn-h-inidx-at k outs) (fq468-final-rms-raw-input-pin 'input-row k outs))
        (equal (qfn-h-inlast-at k outs) (fq468-final-rms-raw-input-pin 'input-last k outs)))
   :hints (("Goal"
            :in-theory (e/d (qfn-h-inv-at qfn$h-inv qfn-h-inidx-at qfn$h-inidx
                             qfn-h-inlast-at qfn$h-inlast fq468-final-rms-raw-input-pin)
                            (lhs-eval-zx nth))))
   :rule-classes nil))

(defthm fq468-g50-final-rms-modeled-lane-offer-qualifies-one-child-capture
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 66 (fq468-final-rms-lane-read-phase prep age))))
    (implies (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-modeled-lane-clocks prep age row image envs outs)
                  (fq468-final-rms-child-capture-controls offer envs outs))
             (fq468-final-rms-child-capture-clock t row offer envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-model-lane-reaches-the-normalizer-ingress (lane row))
                 (:instance fq468-final-rms-normalizer-input-flags-are-the-raw-lane-flags
                            (k (+ 66 (fq468-final-rms-lane-read-phase prep age)))
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-final-rms-child-capture-controls fq468-final-rms-child-capture-clock)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-modeled-lane-clocks
                            fq468-final-rms-lane-read-phase fq468-final-rms-raw-input-pin
                            fq468-final-rms-input-schedule-clock qfn-physical-clock
                            qfn-regs-ok-at qfn-signals-ok-at qfn-range-at
                            acl2::fq468-final-rms-raw-values acl2::fq468-final-rms-source-exponent
                            logext nth))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defun fq468-final-rms-child-idle-prefix-induct (n k)
   (if (zp n)
       k
     (fq468-final-rms-child-idle-prefix-induct (1- n) (+ 2 k)))))

(local
 (defthm fq468-final-rms-capture-window-prepends-its-idle-clocks
   (implies (and (natp n) (natp k) (natp row)
                 (fq468-final-rms-child-capture-window (acl2::ssv-repeat n nil) row k envs outs)
                 (fq468-final-rms-child-capture-window tail row (+ k (* 2 n)) envs outs))
            (fq468-final-rms-child-capture-window
             (append (acl2::ssv-repeat n nil) tail) row k envs outs))
   :hints (("Goal"
            :induct (fq468-final-rms-child-idle-prefix-induct n k)
            :in-theory (e/d (acl2::ssv-repeat) (fq468-final-rms-child-capture-clock))
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-modeled-divider-trace-has-its-quiet-input-window
   (let* ((outs (fq468-outputs envs initst))
          (read (fq468-final-rms-lane-read-phase prep age)))
     (implies (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                   (fq468-g50-final-rms-modeled-lane-clocks prep age row image envs outs))
              (fq468-final-rms-controller-quiet-window 33 read outs)))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-lane-service-accepts-the-modeled-divider-operands
                             (lane row))
                  (:instance fq468-g50-final-rms-lane-computation-keeps-the-raw-input-closed-until-the-offer-clock
                             (read (fq468-final-rms-lane-read-phase prep age))
                             (lane row) (word (loghead 16 (nth row (cdr frame))))
                             (den (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame)))))
            :in-theory (e/d (fq468-g50-final-rms-modeled-lane-clocks
                             fq468-g50-final-rms-divider-offer-window fq468-final-rms-lane-read-phase)
                            (fq468-outputs fsm-eval g50-candidate-board-fsm
                             fq468-g50-final-rms-modeled-vector-and-root fq468-final-divider-hold-window
                             fq468-final-divider-lane-read fq468-g50-final-rms-gamma-request
                             fq468-g50-final-rms-selector-clock fq468-g50-final-rms-raw-offer-clock
                             fq468-g50-final-rms-gamma-hold-window fq468-final-rms-gain-clock
                             fq468-final-rms-controller-quiet-window fqdf-health fqdf-start fqdf-p fqdj-window
                             loghead nth acl2::ssv-rms-radicand acl2::ssv-isqrt))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-one-modeled-lane-opens-exactly-its-child-input-clock
  (let* ((outs (fq468-outputs envs initst))
         (read (fq468-final-rms-lane-read-phase prep age))
         (offer (+ 66 read)))
    (implies (and (natp read) (< row 256)
                  (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-modeled-lane-clocks prep age row image envs outs)
                  (fq468-final-rms-child-capture-position row read outs)
                  (fq468-final-rms-child-capture-control-window 33 read envs outs)
                  (fq468-final-rms-child-capture-controls offer envs outs))
             (and (fq468-final-rms-child-capture-window
                   (append (acl2::ssv-repeat 33 nil) '(t)) row read envs outs)
                  (fq468-final-rms-child-capture-position (+ 1 row) (+ 2 offer) outs))))
  :hints (("Goal"
           :use (fq468-final-rms-modeled-divider-trace-has-its-quiet-input-window
                 (:instance fq468-g50-final-rms-quiet-controller-window-holds-the-child-at-one-row
                            (n 33) (k (fq468-final-rms-lane-read-phase prep age)))
                 fq468-g50-final-rms-modeled-lane-offer-qualifies-one-child-capture
                 (:instance fq468-g50-final-rms-child-capture-advances-only-on-its-ordered-input
                            (take t) (k (+ 66 (fq468-final-rms-lane-read-phase prep age))))
                 (:instance fq468-final-rms-capture-window-prepends-its-idle-clocks
                            (n 33) (k (fq468-final-rms-lane-read-phase prep age)) (tail '(t))
                            (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-modeled-lane-clocks
                            fq468-final-rms-lane-read-phase fq468-final-rms-controller-quiet-window
                            fq468-final-rms-child-capture-position fq468-final-rms-child-capture-controls
                            fq468-final-rms-child-capture-control-window fq468-final-rms-child-capture-clock
                            acl2::ssv-repeat fq468-final-rms-normalizer-takes-input))
           :do-not-induct t))
  :rule-classes nil)
