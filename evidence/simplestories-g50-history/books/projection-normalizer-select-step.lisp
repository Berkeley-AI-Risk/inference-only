(in-package "SV")

(include-book "projection-normalizer-fit-record" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-fit-sweep-operands-p (k outs)
  (let ((rows (fq468-projection-fit-pin 'rows-seen k outs))
        (scan (fq468-projection-fit-pin 'scan-seen k outs)))
    (and (unsigned-byte-p 10 rows) (<= rows 682)
         (unsigned-byte-p 10 scan) (< scan rows)
         (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen k outs))
         (unsigned-byte-p 1 (fq468-projection-fit-pin 'nonzero-seen k outs)))))

(defund fq468-projection-fit-sweep-state (k outs)
  (list (fq468-projection-fit-pin 'phase-seen k outs)
        (fq468-projection-fit-pin 'rows-seen k outs)
        (fq468-projection-fit-pin 'scan-seen k outs)
        (logext 8 (fq468-projection-fit-pin 'candidate-seen k outs))
        (fq468-projection-fit-pin 'nonzero-seen k outs)))

(defund fq468-projection-fit-sweep-next (rows scan candidate nonzero fit zero)
  (let* ((last (equal (+ 1 scan) rows))
         (have-value (or (equal zero 0) (equal nonzero 1)))
         (best (if (and (or last (equal zero 0)) (< candidate fit)) fit candidate)))
    (list (cond ((not last) 2) (have-value 4) (t 7))
          rows
          (if last 0 (+ 1 scan))
          (if (and last (not have-value)) 0 best)
          (if have-value 1 0))))

(local (defthm fq468-projection-fit-scan-cursor-is-the-ram-address
  (equal (fq468-projection-fit-pin 'scan-seen k outs)
         (fq468-projection-record-ram-pin 'scan-seen k outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-fit-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                                  fq468-projection-normalizer-fit-pipeline-fsm-output-map
                                  fq468-projection-normalizer-record-ram-fsm-output-map)
                                 (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil))

(local (defthm fq468-projection-fit-one-decode-clock-retains-the-sweep-operands
  (let* ((outs (fq468-outputs envs initst)) (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-sweep-operands-p k outs)
                  (member-equal (fq468-projection-fit-pin 'phase-seen k outs) '(2 11 12)))
             (and (fq468-projection-fit-sweep-operands-p after outs)
                  (equal (fq468-projection-fit-pin 'rows-seen after outs)
                         (fq468-projection-fit-pin 'rows-seen k outs))
                  (equal (fq468-projection-fit-pin 'scan-seen after outs)
                         (fq468-projection-fit-pin 'scan-seen k outs))
                  (equal (fq468-projection-fit-pin 'candidate-seen after outs)
                         (fq468-projection-fit-pin 'candidate-seen k outs))
                  (equal (fq468-projection-fit-pin 'nonzero-seen after outs)
                         (fq468-projection-fit-pin 'nonzero-seen k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-normalizer-retains-select-state-during-fit-decode
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-fit-sweep-operands-p fq468-projection-fit-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            acl2::take-of-1 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-fit-decode-retains-the-sweep-operands-until-evaluation
  (let* ((outs (fq468-outputs envs initst)) (eval (+ 6 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-live-clock (+ 2 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 4 k) envs outs)
                  (equal (fq468-projection-fit-pin 'phase-seen k outs) 2)
                  (equal (fq468-projection-fit-pin 'phase-seen (+ 2 k) outs) 11)
                  (equal (fq468-projection-fit-pin 'phase-seen (+ 4 k) outs) 12)
                  (fq468-projection-fit-sweep-operands-p k outs))
             (and (fq468-projection-fit-sweep-operands-p eval outs)
                  (equal (fq468-projection-fit-pin 'rows-seen eval outs) (fq468-projection-fit-pin 'rows-seen k outs))
                  (equal (fq468-projection-fit-pin 'scan-seen eval outs) (fq468-projection-fit-pin 'scan-seen k outs))
                  (equal (fq468-projection-fit-pin 'candidate-seen eval outs)
                         (fq468-projection-fit-pin 'candidate-seen k outs))
                  (equal (fq468-projection-fit-pin 'nonzero-seen eval outs)
                         (fq468-projection-fit-pin 'nonzero-seen k outs)))))
  :hints (("Goal"
           :use (fq468-projection-fit-one-decode-clock-retains-the-sweep-operands
                 (:instance fq468-projection-fit-one-decode-clock-retains-the-sweep-operands (k (+ 2 k)))
                 (:instance fq468-projection-fit-one-decode-clock-retains-the-sweep-operands (k (+ 4 k))))
           :in-theory (disable fq468-outputs fq468-projection-fit-live-clock fq468-projection-fit-sweep-operands-p
                               fq468-projection-fit-pin)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-fit-evaluation-implements-the-sweep-update
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k))
         (rows (fq468-projection-fit-pin 'rows-seen k outs))
         (scan (fq468-projection-fit-pin 'scan-seen k outs))
         (first-fit (fq468-projection-fit-pin 'first-seen k outs))
         (zero (fq468-projection-fit-pin 'zero-seen k outs)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-sweep-operands-p k outs)
                  (equal (fq468-projection-fit-pin 'phase-seen k outs) 3)
                  (unsigned-byte-p 8 first-fit) (unsigned-byte-p 1 zero))
             (and (equal (fq468-projection-fit-sweep-state after outs)
                         (fq468-projection-fit-sweep-next
                          rows scan (logext 8 (fq468-projection-fit-pin 'candidate-seen k outs))
                          (fq468-projection-fit-pin 'nonzero-seen k outs) (logext 8 first-fit) zero))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen after outs))
                  (implies (equal (+ 1 scan) rows)
                           (equal (fq468-projection-fit-pin 'next-all-fit after outs) 1)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-normalizer-select-eval-advances-the-fit-sweep
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-projection-normalizer-final-select-initializes-the-fit-flag
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-fit-sweep-operands-p fq468-projection-fit-pin fq468-frame-buffer-pin
                            fq468-projection-fit-sweep-state fq468-projection-fit-sweep-next
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p logext lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            acl2::take-of-1 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-select-scan-folds-the-addressed-physical-record
  (let* ((outs (fq468-outputs envs initst))
         (rows (fq468-projection-fit-pin 'rows-seen k outs))
         (scan (fq468-projection-fit-pin 'scan-seen k outs))
         (candidate (logext 8 (fq468-projection-fit-pin 'candidate-seen k outs)))
         (nonzero (fq468-projection-fit-pin 'nonzero-seen k outs))
         (record (fq468-projection-record-slot scan k outs))
         (after (+ 8 k)))
    (implies (and (fq468-projection-fit-sweep-operands-p k outs)
                  (unsigned-byte-p 58 record)
                  (equal (fq468-projection-fit-pin 'phase-seen k outs) 2)
                  (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs)
                  (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-live-clock (+ 2 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 4 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 6 k) envs outs))
             (and (equal (fq468-projection-fit-sweep-state after outs)
                         (fq468-projection-fit-sweep-next
                          rows scan candidate nonzero (fq468-projection-record-fit-exponent record)
                          (if (equal (acl2::nrm-record-raw record) 0) 1 0)))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen after outs))
                  (implies (equal (+ 1 scan) rows)
                           (equal (fq468-projection-fit-pin 'next-all-fit after outs) 1)))))
  :hints (("Goal"
           :use (fq468-g50-projection-select-read-enables-the-record-and-enters-decode
                 (:instance fq468-g50-projection-record-read-loads-the-watched-slot
                   (slot (fq468-projection-fit-pin 'scan-seen k (fq468-outputs envs initst))))
                 (:instance fq468-g50-projection-decoded-fit-record-supplies-its-exponent
                   (k (+ 2 k)))
                 fq468-g50-projection-select-scan-computes-the-fit-exponent-of-its-physical-record
                 (:instance fq468-projection-fit-scan-cursor-is-the-ram-address
                   (outs (fq468-outputs envs initst)))
                 fq468-projection-fit-decode-retains-the-sweep-operands-until-evaluation
                 (:instance fq468-projection-fit-evaluation-implements-the-sweep-update (k (+ 6 k))))
           :in-theory (e/d (fq468-projection-fit-sweep-operands-p)
                           (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-fit-pin fq468-projection-fit-sweep-state
                            fq468-projection-fit-sweep-next fq468-projection-record-ram-pin
                            fq468-projection-record-slot fq468-projection-record-fit-exponent
                            acl2::nrm-record-raw logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
