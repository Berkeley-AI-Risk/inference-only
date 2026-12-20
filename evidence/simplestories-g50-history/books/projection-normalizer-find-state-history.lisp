(in-package "SV")

(include-book "projection-normalizer-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthm fq468-projection-find-cursor-is-the-record-ram-address
  (equal (fq468-projection-record-ram-pin 'scan-seen k outs)
         (fq468-projection-find-pin 'scan-seen k outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-find-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                                  fq468-projection-normalizer-find-clock-fsm-output-map
                                  fq468-projection-normalizer-record-ram-fsm-output-map)
                                 (lhs-eval-zx lhs-eval-zx-of-cons nth)))))

(defthm fq468-projection-find-scan-register-tuple-identifies-its-fields
  (implies (equal (fq468-projection-find-scan-registers k outs) tuple)
           (and (equal (first tuple) (fq468-projection-find-pin 'rows-seen k outs))
                (equal (second tuple) (fq468-projection-find-pin 'scan-seen k outs))
                (equal (third tuple) (fq468-projection-find-pin 'candidate-seen k outs))
                (equal (fourth tuple) (fq468-projection-find-pin 'all-fit-seen k outs))))
  :hints (("Goal" :in-theory (enable fq468-projection-find-scan-registers)))
  :rule-classes nil)

(defthm fq468-projection-find-scan-registers-remain-defined-when-held
  (implies (and (equal (fq468-projection-find-scan-registers after outs)
                       (fq468-projection-find-scan-registers k outs))
                (fq468-projection-find-scan-registers-defined-p k outs))
           (fq468-projection-find-scan-registers-defined-p after outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-find-scan-registers fq468-projection-find-scan-registers-defined-p)
                                 (fq468-projection-find-pin unsigned-byte-p)))))

(defthm fq468-g50-projection-find-or-write-read-enters-issue-and-holds-the-scan
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-projection-find-pin 'phase-seen k outs)) (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (member-equal phase '(4 7)))
             (and (equal (fq468-projection-record-ram-pin 'read-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'phase-seen after outs) (+ 1 phase))
                  (equal (fq468-projection-find-scan-registers after outs)
                         (fq468-projection-find-scan-registers k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-find-or-write-read-loads-the-record-for-shifting
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-scan-registers-defined-p fq468-projection-find-scan-registers
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-projection-record-ram-pin
                            fq468-frame-buffer-pin fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-record-ram-fsm-output-map)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                             unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-wait-holds-tuple-while-shift-response-is-low
  (let* ((outs (fq468-outputs envs initst)) (after (+ 2 k))
         (client (fq468-projection-find-pin 'client-seen k outs)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 6)
                  (equal (fq468-projection-find-pin 'response-seen k outs) 0)
                  (unsigned-byte-p 1 client))
             (and (equal (fq468-projection-find-pin 'phase-seen after outs) 6)
                  (equal (fq468-projection-find-pin 'client-seen after outs) client)
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (equal (fq468-projection-find-scan-registers after outs)
                         (fq468-projection-find-scan-registers k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-wait-holds-the-scan-before-a-valid-response
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-scan-registers-defined-p fq468-projection-find-scan-registers
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                             unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             fq468-projection-find-scan-registers-remain-defined-when-held
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-three-wait-clocks-preserve-the-accepted-shift-state
  (let* ((outs (fq468-outputs envs initst)) (after (+ 6 k))
         (client (fq468-projection-find-pin 'client-seen k outs)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-live-clock (+ 2 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 4 k) envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 6)
                  (equal (fq468-projection-find-pin 'response-seen k outs) 0)
                  (equal (fq468-projection-find-pin 'response-seen (+ 2 k) outs) 0)
                  (equal (fq468-projection-find-pin 'response-seen (+ 4 k) outs) 0)
                  (unsigned-byte-p 1 client))
             (and (equal (fq468-projection-find-pin 'phase-seen (+ 2 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen (+ 4 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen after outs) 6)
                  (equal (fq468-projection-find-pin 'client-seen after outs) client)
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (equal (fq468-projection-find-scan-registers after outs)
                         (fq468-projection-find-scan-registers k outs)))))
  :hints (("Goal"
           :use (fq468-projection-wait-holds-tuple-while-shift-response-is-low
                 (:instance fq468-projection-wait-holds-tuple-while-shift-response-is-low (k (+ 2 k)))
                 (:instance fq468-projection-wait-holds-tuple-while-shift-response-is-low (k (+ 4 k))))
           :in-theory (disable fq468-outputs fq468-projection-fit-live-clock fq468-projection-find-pin
                               fq468-projection-find-scan-registers fq468-projection-find-scan-registers-defined-p
                               fq468-projection-find-scan-registers-remain-defined-when-held unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
