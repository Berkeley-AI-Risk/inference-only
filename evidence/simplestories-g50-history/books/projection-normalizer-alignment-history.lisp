(in-package "SV")

(include-book "projection-normalizer-find-control" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-fit-record" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-find-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-normalizer-find-clock-fsm-output-map) key k outs))

(defund fq468-projection-shifter-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-normalizer-shift-operation-fsm-output-map) key k outs))

(defund fq468-projection-find-scan-registers (k outs)
  (list (fq468-projection-find-pin 'rows-seen k outs)
        (fq468-projection-find-pin 'scan-seen k outs)
        (fq468-projection-find-pin 'candidate-seen k outs)
        (fq468-projection-find-pin 'all-fit-seen k outs)))

(defund fq468-projection-find-scan-registers-defined-p (k outs)
  (and (unsigned-byte-p 10 (fq468-projection-find-pin 'rows-seen k outs))
       (unsigned-byte-p 10 (fq468-projection-find-pin 'scan-seen k outs))
       (unsigned-byte-p 8 (fq468-projection-find-pin 'candidate-seen k outs))
       (unsigned-byte-p 1 (fq468-projection-find-pin 'all-fit-seen k outs))))

(defund fq468-projection-shift-clock-window (k envs outs)
  (and (natp k) (<= (+ k 9) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-projection-normalizer-shift-operation-fsm-constraints)
                                               (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 9 (nthcdr k envs)) '(nil nil nil nil nil nil nil nil nil))
       (equal (fq468-projection-shifter-pin 'rst0-seen k outs) 1)
       (equal (fq468-projection-shifter-pin 'clear0-seen k outs) 0)
       (equal (fq468-projection-shifter-pin 'rst1-seen (+ 1 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear1-seen (+ 1 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst2-seen (+ 2 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear2-seen (+ 2 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst3-seen (+ 3 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear3-seen (+ 3 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst4-seen (+ 4 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear4-seen (+ 4 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst5-seen (+ 5 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear5-seen (+ 5 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst6-seen (+ 6 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear6-seen (+ 6 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst7-seen (+ 7 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear7-seen (+ 7 k) outs) 0)
       (equal (fq468-projection-shifter-pin 'rst8-seen (+ 8 k) outs) 1)
       (equal (fq468-projection-shifter-pin 'clear8-seen (+ 8 k) outs) 0)))

(defund fq468-projection-shifter-idle-p (k outs)
  (and (equal (fq468-projection-shifter-pin 'mode-seen k outs) 0)
       (equal (fq468-projection-shifter-pin 'old-response-seen k outs) 0)))

(defund fq468-projection-shift-live-window (k envs outs)
  (and (fq468-projection-shift-clock-window k envs outs)
       (fq468-projection-shifter-idle-p k outs)))

(local (defthm fq468-projection-selected-shift-returns-on-the-fourth-clock
  (let* ((outs (fq468-outputs envs initst))
         (raw (fq468-projection-shifter-pin 'raw-seen k outs))
         (amount (fq468-projection-shifter-pin 'amount-seen k outs))
         (after (+ 8 k)))
    (implies (and (fq468-projection-shift-live-window k envs outs)
                  (equal (fq468-projection-shifter-pin 'offer-seen k outs) 1)
                  (unsigned-byte-p 50 raw) (unsigned-byte-p 9 amount))
             (and (equal (fq468-projection-shifter-pin 'ready k outs) 1)
                  (equal (fq468-projection-shifter-pin 'response2 (+ 2 k) outs) 0)
                  (equal (fq468-projection-shifter-pin 'response4 (+ 4 k) outs) 0)
                  (equal (fq468-projection-shifter-pin 'response6 (+ 6 k) outs) 0)
                  (equal (fq468-projection-shifter-pin 'response after outs) 1)
                  (equal (fq468-projection-shifter-pin 'response-mode after outs) 5)
                  (equal (fq468-projection-shifter-pin 'fault after outs)
                         (if (fq468-shift-fault (logext 50 raw) (logext 9 amount)) 1 0))
                  (equal (fq468-projection-shifter-pin 'result after outs)
                         (fq468-shift-word (logext 50 raw) (logext 9 amount))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-accepted-projection-shift-returns-rounded-word-and-fault
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)) (base-cycle+3 (+ 3 k))
                    (base-cycle+4 (+ 4 k)) (base-cycle+5 (+ 5 k)) (base-cycle+6 (+ 6 k))
                    (base-cycle+7 (+ 7 k)) (base-cycle+8 (+ 8 k))))
           :in-theory (e/d (fq468-outputs fq468-projection-shift-live-window fq468-projection-shifter-pin
                            fq468-projection-shift-clock-window fq468-projection-shifter-idle-p
                            fq468-frame-buffer-pin fq468-projection-normalizer-shift-operation-fsm-output-map)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                             unsigned-byte-p logext fq468-shift-fault fq468-shift-word
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-find-clock-and-shifter-observe-the-same-ports
  (and (equal (fq468-projection-find-pin 'request-valid k outs) (fq468-projection-shifter-pin 'offer-seen k outs))
       (equal (fq468-projection-find-pin 'request-raw k outs) (fq468-projection-shifter-pin 'raw-seen k outs))
       (equal (fq468-projection-find-pin 'request-shift k outs) (fq468-projection-shifter-pin 'amount-seen k outs))
       (equal (fq468-projection-find-pin 'request-ready-seen k outs) (fq468-projection-shifter-pin 'ready k outs))
       (equal (fq468-projection-find-pin 'response-seen k outs) (fq468-projection-shifter-pin 'response k outs))
       (equal (fq468-projection-find-pin 'response-word-seen k outs) (fq468-projection-shifter-pin 'result k outs))
       (equal (fq468-projection-find-pin 'response-fault-seen k outs) (fq468-projection-shifter-pin 'fault k outs))
       (equal (fq468-projection-find-pin 'record-seen k outs) (fq468-projection-record-ram-pin 'next-read k outs))
       (equal (fq468-projection-find-pin 'next-phase k outs) (fq468-projection-find-pin 'phase-seen k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-find-pin fq468-projection-shifter-pin fq468-projection-record-ram-pin
                                  fq468-frame-buffer-pin fq468-projection-normalizer-find-clock-fsm-output-map
                                  fq468-projection-normalizer-shift-operation-fsm-output-map
                                  fq468-projection-normalizer-record-ram-fsm-output-map)
                                 (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil))

(local (defthm fq468-projection-idle-alignment-window-supplies-ready
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-shift-live-window k envs outs)
             (equal (fq468-projection-shifter-pin 'ready k outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-idle-shifter-is-ready-without-an-offer
                    (base-cycle k)))
           :in-theory (e/d (fq468-outputs fq468-projection-shift-live-window fq468-projection-shifter-pin
                            fq468-projection-shift-clock-window fq468-projection-shifter-idle-p
                            fq468-frame-buffer-pin fq468-projection-normalizer-shift-operation-fsm-output-map)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-early-shift-observers-use-the-controller-valid-wire
  (let ((valid (fq468-projection-find-pin 'response-seen k outs)))
    (and (equal (fq468-projection-shifter-pin 'response2 k outs) valid)
         (equal (fq468-projection-shifter-pin 'response4 k outs) valid)
         (equal (fq468-projection-shifter-pin 'response6 k outs) valid)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-find-pin fq468-projection-shifter-pin fq468-frame-buffer-pin
                                  fq468-projection-normalizer-find-clock-fsm-output-map
                                  fq468-projection-normalizer-shift-operation-fsm-output-map)
                                 (lhs-eval-zx lhs-eval-zx-of-cons nth))))))

(defund fq468-projection-issue-operands-p (k outs)
  (and (unsigned-byte-p 58 (fq468-projection-record-ram-pin 'next-read k outs))
       (fq468-projection-find-scan-registers-defined-p k outs)))

(local (defthm fq468-projection-issue-clock-observes-the-alignment-operands
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-projection-find-pin 'phase-seen k outs))
         (record (fq468-projection-record-ram-pin 'next-read k outs))
         (ready (fq468-projection-find-pin 'request-ready-seen k outs))
         (candidate (fq468-projection-find-pin 'candidate-seen k outs)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-issue-operands-p k outs) (member-equal phase '(5 8))
                  (equal ready 1))
             (and (equal (fq468-projection-find-pin 'request-valid k outs) 1)
                  (equal (fq468-projection-find-pin 'request-raw k outs) (loghead 50 record))
                  (unsigned-byte-p 50 (fq468-projection-find-pin 'request-raw k outs))
                  (equal (fq468-projection-find-pin 'request-shift k outs)
                         (loghead 9 (- (logext 8 candidate) (logext 8 (logtail 50 record)))))
                  (unsigned-byte-p 9 (fq468-projection-find-pin 'request-shift k outs))
                  (equal (fq468-projection-find-pin 'phase-seen (+ 2 k) outs) 6)
                  (equal (fq468-projection-find-pin 'client-seen (+ 2 k) outs) (if (equal phase 5) 0 1))
                  (equal (fq468-projection-find-scan-registers (+ 2 k) outs)
                         (fq468-projection-find-scan-registers k outs)))))
  :hints (("Goal"
           :use (fq468-projection-find-clock-and-shifter-observe-the-same-ports
                 (:instance fq468-g50-projection-accepted-shift-saves-the-client-and-holds-the-scan
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock fq468-projection-issue-operands-p
                            fq468-projection-find-scan-registers fq468-projection-find-scan-registers-defined-p
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-projection-record-ram-pin
                            fq468-frame-buffer-pin fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-record-ram-fsm-output-map bitops::unsigned-byte-p-of-loghead)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                             unsigned-byte-p logext loghead logtail lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-candidate-minus-source-fits-the-shift-port
  (signed-byte-p 9 (- (logext 8 candidate) (logext 8 source)))
  :hints (("Goal" :use ((:instance acl2::logext-bounds (size 8) (i candidate))
                         (:instance acl2::logext-bounds (size 8) (i source)))
           :in-theory (e/d (signed-byte-p integer-range-p) (logext))))))

(local (defthm fq468-projection-alignment-wire-encodings-decode-to-the-model-operands
  (let ((amount (- (logext 8 candidate) (acl2::nrm-record-exponent record))))
    (implies (and (equal request-raw (loghead 50 record))
                  (equal request-shift (loghead 9 amount)))
             (and (equal (logext 50 request-raw) (acl2::nrm-record-raw record))
                  (equal (logext 9 request-shift) amount))))
  :hints (("Goal" :in-theory (e/d (acl2::nrm-record-raw acl2::nrm-record-exponent
                                  bitops::cancel-loghead-under-logext acl2::logext-identity)
                                 (logext loghead logtail signed-byte-p))))
  :rule-classes nil))

(defthm fq468-g50-projection-alignment-returns-the-selected-record-response
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-projection-find-pin 'phase-seen k outs))
         (record (fq468-projection-record-ram-pin 'next-read k outs))
         (value (acl2::nrm-record-raw record))
         (amount (- (logext 8 (fq468-projection-find-pin 'candidate-seen k outs))
                    (acl2::nrm-record-exponent record)))
         (after (+ 8 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-issue-operands-p k outs) (member-equal phase '(5 8))
                  (fq468-projection-shift-live-window k envs outs))
             (and (equal (fq468-projection-find-pin 'phase-seen (+ 2 k) outs) 6)
                  (equal (fq468-projection-find-pin 'client-seen (+ 2 k) outs) (if (equal phase 5) 0 1))
                  (equal (fq468-projection-find-scan-registers (+ 2 k) outs)
                         (fq468-projection-find-scan-registers k outs))
                  (equal (fq468-projection-find-pin 'response-seen (+ 2 k) outs) 0)
                  (equal (fq468-projection-find-pin 'response-seen (+ 4 k) outs) 0)
                  (equal (fq468-projection-find-pin 'response-seen (+ 6 k) outs) 0)
                  (equal (fq468-projection-find-pin 'response-seen after outs) 1)
                  (equal (fq468-projection-shifter-pin 'response-mode after outs) 5)
                  (equal (fq468-projection-find-pin 'response-fault-seen after outs)
                         (if (fq468-shift-fault value amount) 1 0))
                  (equal (fq468-projection-find-pin 'response-word-seen after outs)
                         (fq468-shift-word value amount)))))
  :hints (("Goal"
           :use (fq468-projection-issue-clock-observes-the-alignment-operands
                 fq468-projection-selected-shift-returns-on-the-fourth-clock
                 fq468-projection-idle-alignment-window-supplies-ready
                 (:instance fq468-projection-alignment-wire-encodings-decode-to-the-model-operands
                    (record (fq468-projection-record-ram-pin 'next-read k (fq468-outputs envs initst)))
                    (candidate (fq468-projection-find-pin 'candidate-seen k (fq468-outputs envs initst)))
                    (request-raw (fq468-projection-shifter-pin 'raw-seen k (fq468-outputs envs initst)))
                    (request-shift (fq468-projection-shifter-pin 'amount-seen k (fq468-outputs envs initst))))
                 (:instance fq468-projection-find-clock-and-shifter-observe-the-same-ports
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-find-clock-and-shifter-observe-the-same-ports
                    (k (+ 8 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (acl2::nrm-record-raw acl2::nrm-record-exponent)
                            (fq468-outputs fq468-projection-find-pin fq468-projection-shifter-pin
                             fq468-projection-record-ram-pin fq468-projection-fit-live-clock
                             fq468-projection-find-scan-registers
                             fq468-projection-issue-operands-p fq468-projection-shift-live-window
                             fq468-shift-word fq468-shift-fault logext loghead logtail unsigned-byte-p signed-byte-p))
           :do-not-induct t))
  :rule-classes nil)
