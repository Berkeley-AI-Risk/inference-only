(in-package "SV")

(include-book "kv-write-native-calendar-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-command" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-typed-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-native-ledger-view ()
  (append
   (fq468-kv-stage-remap-probes
    '((state . state-seen) (head . head-seen) (word . word-seen) (persisted . persisted-seen)
      (prefixes . prefixes-seen) (write-valid . request-valid-seen) (write-ready . request-ready-seen)
      (completion-valid . completion-valid-seen) (completion-ready . completion-ready-seen)
      (completion-fault . completion-fault-seen))
    (fq468-kv-write-calendar-ports-fsm-output-map))
   (fq468-kv-stage-remap-probes
    '((write-layer . request-layer) (write-position . request-position)
      (write-head . request-head) (write-word . request-word) (write-shadow . shadow))
    (fq468-kv-write-shadow-ports-fsm-output-map))))

(defund fq468-kv-write-calendar-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-write-calendar-ports-fsm-output-map) k outs))

(defund fq468-kv-write-native-ledger-clock (layer position k envs outs)
  (let* ((rise (+ 1 k))
         (view (fq468-kv-write-native-ledger-view))
         (state (fq468-projection-tile-pin 'state view k outs))
         (head (fq468-projection-tile-pin 'head view k outs))
         (word (fq468-projection-tile-pin 'word view k outs))
         (request-valid (fq468-projection-tile-pin 'write-valid view k outs))
         (request-ready (fq468-projection-tile-pin 'write-ready view k outs))
         (completion (fq468-projection-tile-pin 'completion-valid view k outs))
         (completion-fault (fq468-projection-tile-pin 'completion-fault view k outs)))
    (and (fq468-clock (fq468-kv-write-calendar-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-write-calendar-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-write-calendar-pin 'reset-rise-seen rise outs) 1)
         (equal (fq468-kv-write-calendar-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-kv-write-calendar-pin 'clear-low-seen k outs) 0)
         (equal (fq468-kv-write-calendar-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-kv-write-calendar-pin 'fault-low-seen k outs) 0)
         (equal (fq468-kv-write-calendar-pin 'fault-rise-seen rise outs) 0)
         (equal (fq468-kv-write-calendar-pin 'aborted-seen k outs) 0)
         (equal (fq468-projection-tile-pin 'persisted view k outs) 0)
         (or (equal state 2) (equal state 3))
         (natp layer) (< layer 6)
         (natp position) (< position 2048)
         (equal layer (fq468-kv-write-calendar-pin 'layer-seen k outs))
         (equal position (fq468-kv-write-calendar-pin 'position-seen k outs))
         (unsigned-byte-p 1 head) (unsigned-byte-p 4 word) (< word 9)
         (unsigned-byte-p 16 (fq468-kv-write-calendar-pin 'ke-seen k outs))
         (unsigned-byte-p 16 (fq468-kv-write-calendar-pin 've-seen k outs))
         (unsigned-byte-p 72 (fq468-projection-tile-pin 'prefixes view k outs))
         (unsigned-byte-p 1 request-valid) (unsigned-byte-p 1 request-ready)
         (unsigned-byte-p 1 completion) (unsigned-byte-p 1 completion-fault)
         (or (equal completion 0) (equal completion-fault 0))
         (equal (fq468-kv-write-calendar-pin 'rise-request-valid-seen rise outs) request-valid)
         (equal (fq468-kv-write-calendar-pin 'rise-request-ready-seen rise outs) request-ready)
         (equal (fq468-kv-write-calendar-pin 'rise-completion-valid-seen rise outs) completion)
         (equal (fq468-kv-write-calendar-pin 'rise-completion-fault-seen rise outs) completion-fault)
         (if (equal state 2)
             (fq468-kv-write-native-typed-clock k envs outs)
           (and (fq468-clock (fq468-kv-write-data-ports-fsm-constraints) k envs outs)
                (unsigned-byte-p 1 (fq468-kv-write-native-pin 'live-seen k outs))
                (unsigned-byte-p 1 (fq468-kv-write-native-pin 'mv-seen k outs))
                (unsigned-byte-p 1 (fq468-kv-write-native-pin 'md-seen k outs))
                (unsigned-byte-p 1 (fq468-kv-write-native-pin 'mr-seen k outs)))))))

(local (defthm fq468-kv-write-calendar-low-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-g50-kv-write-calendar-sample-has-its-physical-descriptor
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-kv-write-native-ledger-view))
         (state (fq468-projection-tile-pin 'state view k outs))
         (head (fq468-projection-tile-pin 'head view k outs))
         (word (fq468-projection-tile-pin 'word view k outs)))
    (implies (fq468-kv-write-native-ledger-clock layer position k envs outs)
             (and (equal (fq468-projection-tile-pin 'write-valid view k outs) (if (equal state 2) 1 0))
                  (implies (equal state 2)
                           (equal (fq468-kv-write-descriptor view k outs)
                                  (list layer position head word
                                        (fq468-kv-write-shadow-address layer position head word)))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-mapper-encodes-the-typed-descriptor (base-cycle k))
                 (:instance fq468-g50-kv-write-command-selects-its-address-without-payload-data (base-cycle k))
                 (:instance fq468-kv-write-calendar-low-sample-has-no-overrides (samples (nthcdr k envs))))
           :in-theory
           (e/d (fq468-kv-write-native-ledger-clock fq468-kv-write-native-typed-clock
                 fq468-kv-write-native-ledger-view fq468-kv-write-calendar-pin fq468-kv-write-native-pin
                 fq468-kv-write-shadow-pin fq468-kv-write-descriptor fq468-clock fq468-outputs
                 fq468-kv-write-calendar-ports-fsm-output-map fq468-kv-write-shadow-ports-fsm-output-map
                 fq468-kv-write-data-ports-fsm-output-map fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take logapp fq468-kv-write-shadow-address lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-write-qualified-writes-and-completions-advance-the-ordered-ledger
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-write-native-ledger-clock layer position k envs outs)
             (fq468-kv-write-clock layer position (fq468-kv-write-native-ledger-view) k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-clock-advances-only-the-issued-or-completed-word
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 fq468-g50-kv-write-calendar-sample-has-its-physical-descriptor)
           :in-theory
           (e/d (fq468-kv-write-native-ledger-clock fq468-kv-write-clock fq468-kv-write-descriptor
                 fq468-kv-write-native-ledger-view fq468-kv-write-calendar-pin fq468-clock fq468-outputs
                 fq468-kv-write-calendar-ports-fsm-output-map fq468-kv-write-shadow-ports-fsm-output-map
                 fq468-kv-write-request-taken fq468-kv-write-completion-taken fq468-projection-tile-pin
                 unsigned-byte-p integer-range-p)
                (fq468-kv-write-native-typed-clock fq468-kv-write-native-pin fsm-eval g50-candidate-board-fsm
                 lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take logapp fq468-kv-write-shadow-address
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-write-native-ledger-window (n k layer position envs outs)
  (if (zp n)
      t
    (and (fq468-kv-write-native-ledger-clock layer position k envs outs)
         (fq468-kv-write-native-ledger-window (1- n) (+ 2 k) layer position envs outs))))

(local (defthm fq468-g50-kv-write-native-window-instantiates-the-ordered-ledger
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-write-native-ledger-window n k layer position envs outs)
             (fq468-kv-write-window n k layer position (fq468-kv-write-native-ledger-view) outs)))
  :hints (("Goal"
           :induct (fq468-kv-write-native-ledger-window n k layer position envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-write-native-ledger-clock
                               fq468-kv-write-native-ledger-view fq468-kv-write-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-write-qualified-writes-and-completions-advance-the-ordered-ledger))
  :rule-classes nil))

(defthm fq468-g50-kv-write-native-persisted-row-retires-all-eighteen-typed-writes
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-kv-write-native-ledger-view))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'state view k outs) 2)
                  (equal (fq468-projection-tile-pin 'head view k outs) 0)
                  (equal (fq468-projection-tile-pin 'word view k outs) 0)
                  (fq468-kv-write-native-ledger-window n k layer position envs outs)
                  (equal (fq468-projection-tile-pin 'state view end outs) 4))
             (and (equal (fq468-kv-write-request-history n k view outs)
                         (fq468-kv-write-reference-history 18 0 layer position))
                  (equal (fq468-kv-write-completion-count n k view outs) 18)
                  (equal (fq468-projection-tile-pin 'prefixes view end outs)
                         (fq468-projection-tile-pin 'prefixes view k outs)))))
  :hints (("Goal"
           :use (fq468-g50-kv-write-native-window-instantiates-the-ordered-ledger
                 (:instance fq468-kv-write-pending-contains-two-completed-head-rows-before-commit
                   (cache (fq468-kv-write-native-ledger-view)) (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-projection-tile-pin fq468-kv-write-native-ledger-view
                               fq468-kv-write-native-ledger-window fq468-kv-write-window
                               fq468-kv-write-request-history fq468-kv-write-reference-history
                               fq468-kv-write-completion-count)
           :do-not-induct t))
  :rule-classes nil)
