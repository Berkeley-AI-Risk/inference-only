(in-package "SV")

(include-book "projection-normalizer-write-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-evaluation" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-write-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-normalizer-write-clock-fsm-output-map) key k outs))

(defund fq468-projection-written-result (k outs)
  (list (fq468-projection-write-pin 'result-row-seen k outs)
        (fq468-projection-write-pin 'result-mantissa-seen k outs)
        (fq468-projection-write-pin 'result-exponent-seen k outs)
        (fq468-projection-write-pin 'result-last-seen k outs)))

(defund fq468-projection-written-result-defined-p (k outs)
  (and (unsigned-byte-p 10 (fq468-projection-write-pin 'result-row-seen k outs))
       (unsigned-byte-p 16 (fq468-projection-write-pin 'result-mantissa-seen k outs))
       (unsigned-byte-p 8 (fq468-projection-write-pin 'result-exponent-seen k outs))
       (unsigned-byte-p 1 (fq468-projection-write-pin 'result-last-seen k outs))))

(defthm fq468-g50-projection-write-alignment-installs-the-physical-result
  (let* ((outs (fq468-outputs envs initst))
         (rows (fq468-projection-find-pin 'rows-seen k outs))
         (slot (fq468-projection-find-pin 'scan-seen k outs))
         (candidate (fq468-projection-find-pin 'candidate-seen k outs))
         (word (fq468-projection-find-pin 'response-word-seen k outs))
         (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 6)
                  (< 0 rows) (< slot rows)
                  (equal (fq468-projection-find-pin 'client-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'response-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'response-fault-seen k outs) 0)
                  (unsigned-byte-p 64 word)
                  (acl2::ssv-i16-p (logext 64 word)))
             (and (equal (fq468-projection-find-pin 'response-ready k outs) 1)
                  (equal (fq468-projection-find-pin 'phase-seen after outs) 9)
                  (equal (fq468-projection-find-pin 'fault-seen after outs) 0)
                  (equal (fq468-projection-find-scan-registers after outs)
                         (fq468-projection-find-scan-registers k outs))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (equal (fq468-projection-written-result after outs)
                         (list slot (loghead 16 word) candidate (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-projection-written-result-defined-p after outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-write-response-publishes-the-rounded-result
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-scan-registers-defined-p fq468-projection-find-scan-registers
                            fq468-projection-find-pin fq468-projection-fit-pin fq468-projection-write-pin
                            fq468-projection-written-result fq468-projection-written-result-defined-p
                            fq468-frame-buffer-pin fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-write-clock-fsm-output-map acl2::ssv-i16-p
                            bitops::unsigned-byte-p-of-loghead)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take loghead logext unsigned-byte-p
                            fq468-projection-find-scan-registers-remain-defined-when-held
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-nonfinal-result-cursor-increment-uses-ten-bits
  (implies (and (unsigned-byte-p 10 slot) (unsigned-byte-p 10 rows) (< slot rows))
           (unsigned-byte-p 10 (+ 1 slot)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

(defthm fq468-g50-projection-qualified-result-clock-holds-or-transfers
  (let* ((outs (fq468-outputs envs initst))
         (rows (fq468-projection-find-pin 'rows-seen k outs))
         (slot (fq468-projection-find-pin 'scan-seen k outs))
         (last (fq468-projection-write-pin 'result-last-seen k outs))
         (ready (fq468-projection-write-pin 'ready-seen k outs))
         (retire (equal ready 1))
         (advance (and retire (equal last 0)))
         (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 9)
                  (< 0 rows) (< slot rows) (unsigned-byte-p 1 ready)
                  (fq468-projection-written-result-defined-p k outs)
                  (equal last (if (equal (+ 1 slot) rows) 1 0)))
             (and (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-find-pin 'phase-seen after outs)
                         (if retire (if advance 7 10) 9))
                  (equal (fq468-projection-find-pin 'fault-seen after outs) 0)
                  (equal (fq468-projection-find-pin 'rows-seen after outs) rows)
                  (equal (fq468-projection-find-pin 'scan-seen after outs) (if advance (+ 1 slot) slot))
                  (equal (fq468-projection-find-pin 'candidate-seen after outs)
                         (fq468-projection-find-pin 'candidate-seen k outs))
                  (equal (fq468-projection-find-pin 'all-fit-seen after outs)
                         (fq468-projection-find-pin 'all-fit-seen k outs))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (equal (fq468-projection-written-result after outs)
                         (fq468-projection-written-result k outs))
                  (fq468-projection-written-result-defined-p after outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-result-holds-or-advances-on-acceptance
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-scan-registers-defined-p fq468-projection-find-pin fq468-projection-fit-pin
                            fq468-projection-write-pin fq468-projection-written-result fq468-projection-written-result-defined-p
                            fq468-frame-buffer-pin fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-write-clock-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-qualified-done-clock-holds-or-retires
  (let* ((outs (fq468-outputs envs initst))
         (ready (fq468-projection-write-pin 'done-ready-seen k outs))
         (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 10)
                  (unsigned-byte-p 1 ready))
             (and (equal (fq468-projection-write-pin 'done-valid k outs) 1)
                  (equal (fq468-projection-find-pin 'phase-seen after outs) (if (equal ready 1) 0 10))
                  (equal (fq468-projection-find-pin 'fault-seen after outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-done-holds-until-accepted
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-pin fq468-projection-fit-pin fq468-projection-write-pin
                            fq468-frame-buffer-pin fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-write-clock-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
