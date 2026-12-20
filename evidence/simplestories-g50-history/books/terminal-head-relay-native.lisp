(in-package "SV")

(include-book "terminal-frame-relay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-relay-shell-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-relay-memory-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-activation-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-native-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-terminal-head-shell-view ()
  (fq468-head-rename-result-probes '((phase . phase-seen) (stream-index . row-seen))
                                   (fq468-head-relay-shell-fsm-output-map)))

(defund fq468-g50-terminal-head-ram-view ()
  (cons (cons 'stored-exponent (cdr (hons-get 'exponent-seen (fq468-head-relay-shell-fsm-output-map))))
        (fq468-head-rename-result-probes
         '((memory . memory-seen) (read-row . row-seen) (read-word . saved-seen)
           (write . write-seen) (write-row . wr-seen) (write-word . word-seen))
         (fq468-head-relay-memory-fsm-output-map))))

(defund fq468-g50-terminal-head-consumer-view ()
  (fq468-head-rename-result-probes
   '((input-valid . head-valid) (input-ready . head-ready) (input-row . head-row)
     (input-word . head-word) (input-exponent . head-exponent) (input-last . head-last)
     (capture . receiver-write) (layer . receiver-layer) (job . receiver-job))
   (fq468-terminal-head-activation-fsm-output-map)))

(defund fq468-g50-head-relay-datapath-clock (k envs outs)
  (let ((raw (fq468-terminal-head-activation-fsm-output-map)))
    (and (natp k) (< k (len envs))
         (lhprobe-constraintlist-overridemux-eval (fq468-terminal-head-activation-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-projection-tile-pin 'phase-seen raw k outs) 8))))

(defund fq468-g50-head-relay-send-inputs (row k outs)
  (let* ((raw (fq468-terminal-head-activation-fsm-output-map))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (word (fq468-projection-tile-pin 'read-word (fq468-g50-terminal-head-ram-view) k outs)))
    (and (unsigned-byte-p 16 word)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'input-ready consumer k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'start-seen raw k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'done-seen raw k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'receiver-ready-seen raw k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'exp-seen raw k outs))
         (equal (fq468-projection-tile-pin 'fault-seen raw k outs) 0)
         (equal (fq468-projection-tile-pin 'clear-seen raw k outs) 0)
         (equal (fq468-projection-tile-pin 'columns-seen raw k outs) 256)
         (equal (fq468-projection-tile-pin 'row-seen raw k outs) row)
         (equal (fq468-projection-tile-pin 'count-seen raw k outs) row)
         (implies (equal (fq468-projection-tile-pin 'input-ready consumer k outs) 1)
                  (not (equal word 32768))))))

(defund fq468-g50-head-relay-sample (values exponent k envs outs)
  (let* ((shell (fq468-g50-terminal-head-shell-view))
         (ram (fq468-g50-terminal-head-ram-view))
         (phase (fq468-projection-tile-pin 'phase shell k outs))
         (row (fq468-projection-tile-pin 'stream-index shell k outs)))
    (and (fq468-g50-head-shell-live-clock k envs outs)
         (fq468-g50-head-relay-datapath-clock k envs outs)
         (unsigned-byte-p 8 row)
         (equal (fq468-projection-tile-pin 'stored-exponent ram k outs) (loghead 8 exponent))
         (case phase
           (18 (equal (fq468-projection-scratch-cell 256 row ram k outs) (loghead 16 (nth row values))))
           (19 (fq468-g50-head-relay-send-inputs row k outs))
           (otherwise nil)))))

(local
 (defthm fq468-head-relay-takes-the-shell-clock-without-override
   (implies (fq468-g50-head-shell-clock-environment k envs outs)
            (and (natp k) (<= (+ k 3) (len envs))
                 (lhprobe-constraintlist-overridemux-eval (fq468-head-relay-shell-fsm-constraints)
                                                        (nthcdr k envs) (nthcdr k outs))
                 (lhprobe-constraintlist-overridemux-eval (fq468-head-relay-memory-fsm-constraints)
                                                        (nthcdr k envs) (nthcdr k outs))
                 (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-shell-clock-environment)
                                  (lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))))))

(local
 (defthm fq468-head-relay-ram-rails-have-the-elaborated-width
   (let ((memory (fq468-projection-tile-pin 'memory (fq468-g50-terminal-head-ram-view) k outs)))
     (and (unsigned-byte-p 4096 (4vec->upper memory))
          (unsigned-byte-p 4096 (4vec->lower memory))))
   :hints (("Goal" :in-theory (enable fq468-g50-terminal-head-ram-view fq468-projection-tile-pin
                                     lhs-eval-zx 4vec-concat 4vec-zero-ext)))
   :rule-classes nil))

(local
 (defthm fq468-head-relay-reconstructs-known-and-unknown-bits-of-the-memory
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local
 (defthm fq468-g50-head-relay-native-read-binds-the-addressed-final-rms-cell
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-terminal-head-shell-view))
          (ram (fq468-g50-terminal-head-ram-view))
          (row (fq468-projection-tile-pin 'stream-index shell k outs)))
     (implies (and (fq468-g50-head-shell-clock-environment k envs outs)
                   (equal (fq468-projection-tile-pin 'phase shell k outs) 18)
                   (unsigned-byte-p 8 row)
                   (integerp (fq468-projection-scratch-cell 256 row ram k outs)))
              (and (equal (fq468-projection-tile-pin 'read-row ram k outs) row)
                   (equal (fq468-projection-tile-pin 'read-word ram (+ 2 k) outs)
                          (fq468-projection-scratch-cell 256 row ram k outs)))))
   :hints (("Goal"
            :use ((:instance fq468-head-relay-ram-rails-have-the-elaborated-width
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-head-relay-takes-the-shell-clock-without-override
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-g50-head-relay-reads-the-final-rms-cell
                             (base-cycle k) (base-cycle+2 (+ 2 k))
                             (hi (4vec->upper (fq468-projection-tile-pin 'memory (fq468-g50-terminal-head-ram-view)
                                                k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                             (lo (4vec->lower (fq468-projection-tile-pin 'memory (fq468-g50-terminal-head-ram-view)
                                                k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
            :in-theory (e/d (fq468-g50-terminal-head-shell-view fq468-g50-terminal-head-ram-view
                             fq468-projection-tile-pin fq468-projection-scratch-cell)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx 4vec-part-select
                             4vec 4vec->upper 4vec->lower unsigned-byte-p
                             fq468-g50-head-shell-clock-environment lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar nth nthcdr take))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-g50-head-relay-native-send-holds-the-registered-word
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-terminal-head-shell-view))
          (ram (fq468-g50-terminal-head-ram-view)))
     (implies (and (fq468-g50-head-shell-clock-environment k envs outs)
                   (equal (fq468-projection-tile-pin 'phase shell k outs) 19)
                   (unsigned-byte-p 16 (fq468-projection-tile-pin 'read-word ram k outs)))
              (equal (fq468-projection-tile-pin 'read-word ram (+ 2 k) outs)
                     (fq468-projection-tile-pin 'read-word ram k outs))))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-relay-holds-the-word-till-consumed
                             (base-cycle k) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-head-relay-takes-the-shell-clock-without-override
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-g50-terminal-head-shell-view fq468-g50-terminal-head-ram-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             fq468-g50-head-shell-clock-environment lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar nth nthcdr take))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-relay-unsigned-index-is-in-the-frame
   (implies (unsigned-byte-p 8 row) (and (natp row) (< row 256)))
   :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
   :rule-classes :forward-chaining))

(defthm fq468-g50-head-relay-read-establishes-the-physical-frame-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-terminal-head-shell-view))
         (ram (fq468-g50-terminal-head-ram-view))
         (consumer (fq468-g50-terminal-head-consumer-view)))
    (implies (and (fq468-g50-head-relay-sample values exponent k envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 18))
             (fq468-terminal-relay-clock t values exponent shell ram consumer k outs)))
  :hints (("Goal"
           :use (fq468-g50-head-relay-native-read-binds-the-addressed-final-rms-cell
                 (:instance fq468-head-relay-takes-the-shell-clock-without-override
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-relay-shell-read-opens-the-send-state
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-terminal-head-selects-the-tied-projection-job (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-relay-sample fq468-g50-head-relay-datapath-clock
                            fq468-g50-head-shell-live-clock fq468-g50-terminal-head-shell-view
                            fq468-g50-terminal-head-ram-view fq468-g50-terminal-head-consumer-view
                            fq468-terminal-relay-clock fq468-post-frame-input-take fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            unsigned-byte-p integer-range-p fq468-projection-scratch-cell loghead
                            fq468-g50-head-shell-clock-environment lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-relay-send-establishes-the-physical-frame-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-terminal-head-shell-view))
         (ram (fq468-g50-terminal-head-ram-view))
         (consumer (fq468-g50-terminal-head-consumer-view)))
    (implies (and (fq468-g50-head-relay-sample values exponent k envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 19))
             (fq468-terminal-relay-clock t values exponent shell ram consumer k outs)))
  :hints (("Goal"
           :use (fq468-g50-head-relay-native-send-holds-the-registered-word
                 (:instance fq468-head-relay-takes-the-shell-clock-without-override
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-relay-shell-presents-and-retires-the-indexed-word
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-terminal-head-load-writes-the-same-qualified-activation (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-relay-sample fq468-g50-head-relay-send-inputs
                            fq468-g50-head-relay-datapath-clock fq468-g50-head-shell-live-clock
                            fq468-g50-terminal-head-shell-view fq468-g50-terminal-head-ram-view
                            fq468-g50-terminal-head-consumer-view fq468-terminal-relay-clock
                            fq468-post-frame-input-take fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            unsigned-byte-p integer-range-p fq468-projection-scratch-cell loghead
                            fq468-g50-head-shell-clock-environment lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-head-relay-samples (n k values exponent envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-relay-sample values exponent k envs outs)
         (fq468-g50-head-relay-samples (1- n) (+ 2 k) values exponent envs outs))))

(local
 (defthm fq468-head-relay-sample-is-read-or-send
   (implies (fq468-g50-head-relay-sample values exponent k envs outs)
            (member-equal (fq468-projection-tile-pin 'phase (fq468-g50-terminal-head-shell-view) k outs)
                          '(18 19)))
   :hints (("Goal" :in-theory (enable fq468-g50-head-relay-sample)))
   :rule-classes nil))

(defthm fq468-g50-head-relay-samples-establish-the-ordered-frame-window
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-relay-samples n k values exponent envs outs)
             (fq468-terminal-relay-window n k t values exponent
                                          (fq468-g50-terminal-head-shell-view)
                                          (fq468-g50-terminal-head-ram-view)
                                          (fq468-g50-terminal-head-consumer-view) outs)))
  :hints (("Goal" :induct (fq468-g50-head-relay-samples n k values exponent envs
                                                     (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-relay-sample
                               fq468-terminal-relay-clock))
          ("Subgoal *1/2"
           :use (fq468-g50-head-relay-read-establishes-the-physical-frame-clock
                 fq468-g50-head-relay-send-establishes-the-physical-frame-clock
                 (:instance fq468-head-relay-sample-is-read-or-send
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))))
  :rule-classes nil)

(defthm fq468-g50-head-relay-captures-the-final-rms-frame-in-all-256-physical-writes
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-terminal-head-shell-view))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records n k consumer outs)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 18)
                  (equal (fq468-projection-tile-pin 'stream-index shell k outs) 0)
                  (equal (fq468-projection-tile-pin 'phase shell (+ k (* 2 n)) outs) 20)
                  (fq468-g50-head-relay-samples n k values exponent envs outs))
             (and (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 values exponent)))))
  :hints (("Goal"
           :use (fq468-g50-head-relay-samples-establish-the-ordered-frame-window
                 (:instance fq468-terminal-relay-completion-carries-all-256-inputs
                            (headp t) (shell (fq468-g50-terminal-head-shell-view))
                            (ram (fq468-g50-terminal-head-ram-view))
                            (consumer (fq468-g50-terminal-head-consumer-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-relay-samples
                               fq468-terminal-relay-window fq468-post-frame-input-records
                               fq468-post-frame-reference-records)
           :do-not-induct t))
  :rule-classes nil)
