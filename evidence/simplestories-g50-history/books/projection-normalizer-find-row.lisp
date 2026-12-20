(in-package "SV")

(include-book "projection-normalizer-shift-limit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "projection-normalizer-find-evaluation" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-shift-safety" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-shift-lifecycle" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-find-row-clocks (k envs outs)
  (and (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs)
       (fq468-projection-fit-live-clock k envs outs)
       (fq468-projection-fit-live-clock (+ 2 k) envs outs)
       (fq468-projection-fit-live-clock (+ 4 k) envs outs)
       (fq468-projection-fit-live-clock (+ 6 k) envs outs)
       (fq468-projection-fit-live-clock (+ 8 k) envs outs)
       (fq468-projection-fit-live-clock (+ 10 k) envs outs)
       (fq468-projection-shift-step-clock k envs outs)
       (fq468-projection-shift-clock-window (+ 2 k) envs outs)
       (fq468-projection-shift-step-clock (+ 10 k) envs outs)))

(local (defthm fq468-projection-issued-alignment-preserves-the-scan-until-publication
  (let* ((outs (fq468-outputs envs initst)) (after (+ 8 k))
         (phase (fq468-projection-find-pin 'phase-seen k outs))
         (record (fq468-projection-record-ram-pin 'next-read k outs))
         (value (acl2::nrm-record-raw record))
         (amount (- (logext 8 (fq468-projection-find-pin 'candidate-seen k outs))
                    (acl2::nrm-record-exponent record))))
    (implies (and (fq468-projection-issue-operands-p k outs) (member-equal phase '(5 8))
                  (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-live-clock (+ 2 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 4 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 6 k) envs outs)
                  (fq468-projection-shift-live-window k envs outs))
             (and (equal (fq468-projection-find-pin 'phase-seen (+ 2 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen (+ 4 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen (+ 6 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen after outs) 6)
                  (equal (fq468-projection-shifter-pin 'response-mode after outs) 5)
                  (equal (fq468-projection-find-pin 'client-seen after outs) (if (equal phase 5) 0 1))
                  (equal (fq468-projection-find-scan-registers after outs) (fq468-projection-find-scan-registers k outs))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (equal (fq468-projection-find-pin 'response-seen after outs) 1)
                  (equal (fq468-projection-find-pin 'response-fault-seen after outs)
                         (if (fq468-shift-fault value amount) 1 0))
                  (equal (fq468-projection-find-pin 'response-word-seen after outs) (fq468-shift-word value amount)))))
  :hints (("Goal"
           :use (fq468-g50-projection-alignment-returns-the-selected-record-response
                 (:instance fq468-g50-projection-three-wait-clocks-preserve-the-accepted-shift-state (k (+ 2 k)))
                 (:instance fq468-projection-find-scan-registers-remain-defined-when-held
                    (after (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-issue-operands-p)
                            (fq468-outputs fq468-projection-find-pin fq468-projection-record-ram-pin
                             fq468-projection-fit-live-clock fq468-projection-shift-live-window
                             fq468-projection-find-scan-registers fq468-projection-find-scan-registers-defined-p
                             fq468-projection-find-scan-registers-remain-defined-when-held
                             acl2::nrm-record-raw acl2::nrm-record-exponent logext unsigned-byte-p
                             fq468-shift-word fq468-shift-fault))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-guarded-read-and-shift-present-the-row-response
  (let* ((outs (fq468-outputs envs initst))
         (issue (+ 2 k)) (after (+ 10 k))
         (phase (fq468-projection-find-pin 'phase-seen k outs))
         (value (acl2::nrm-record-raw record))
         (amount (- (logext 8 (fq468-projection-find-pin 'candidate-seen k outs))
                    (acl2::nrm-record-exponent record))))
    (implies (and (fq468-projection-find-row-clocks k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (member-equal phase '(4 7)) (unsigned-byte-p 58 record)
                  (equal (fq468-projection-record-ram-pin 'next-read issue outs) record))
             (and (equal (fq468-projection-find-pin 'phase-seen issue outs) (+ 1 phase))
                  (equal (fq468-projection-find-pin 'phase-seen (+ 4 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen (+ 6 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen (+ 8 k) outs) 6)
                  (equal (fq468-projection-find-pin 'phase-seen after outs) 6)
                  (equal (fq468-projection-shifter-pin 'response-mode after outs) 5)
                  (equal (fq468-projection-find-pin 'client-seen after outs) (if (equal phase 4) 0 1))
                  (equal (fq468-projection-find-scan-registers after outs) (fq468-projection-find-scan-registers k outs))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (equal (fq468-projection-find-pin 'response-seen after outs) 1)
                  (equal (fq468-projection-find-pin 'response-fault-seen after outs)
                         (if (fq468-shift-fault value amount) 1 0))
                  (equal (fq468-projection-find-pin 'response-word-seen after outs) (fq468-shift-word value amount)))))
  :hints (("Goal"
           :use (fq468-g50-projection-find-or-write-read-enters-issue-and-holds-the-scan
                 fq468-g50-projection-qualified-no-issue-clock-preserves-idle-shifter
                 (:instance fq468-projection-issued-alignment-preserves-the-scan-until-publication (k (+ 2 k)))
                 (:instance fq468-projection-find-scan-registers-remain-defined-when-held
                    (after (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-find-scan-register-tuple-identifies-its-fields
                    (k (+ 2 k)) (outs (fq468-outputs envs initst))
                    (tuple (fq468-projection-find-scan-registers k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-find-row-clocks fq468-projection-issue-operands-p fq468-projection-shift-live-window
                            fq468-projection-find-scan-registers)
                            (fq468-outputs fq468-clock fq468-projection-fit-live-clock fq468-projection-shift-clock-window
                             fq468-projection-find-pin fq468-projection-record-ram-pin
                             fq468-projection-find-scan-registers-defined-p
                             fq468-projection-find-scan-registers-remain-defined-when-held
                             acl2::nrm-record-raw acl2::nrm-record-exponent logext unsigned-byte-p
                             fq468-shift-word fq468-shift-fault))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-response-encoding-defines-a-sixty-four-bit-word
  (unsigned-byte-p 64 (fq468-shift-word value amount))
  :hints (("Goal" :in-theory (e/d (fq468-shift-word bitops::unsigned-byte-p-of-loghead)
                                 (loghead fq468-shift-fault fq468-rne-right ash unsigned-byte-p))))))

(defthm fq468-g50-projection-reads-and-aligns-its-physical-record
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq468-projection-find-pin 'scan-seen k outs))
         (record (fq468-projection-record-slot slot k outs))
         (raw (acl2::nrm-record-raw record))
         (exp (acl2::nrm-record-exponent record))
         (candidate (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)))
         (phase (fq468-projection-find-pin 'phase-seen k outs))
         (response (+ 10 k)))
    (implies (and (fq468-projection-find-row-clocks k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (member-equal phase '(4 7)) (< slot 682)
                  (unsigned-byte-p 58 record))
             (and (equal (fq468-projection-find-pin 'phase-seen response outs) 6)
                  (equal (fq468-projection-shifter-pin 'response-mode response outs) 5)
                  (equal (fq468-projection-find-pin 'client-seen response outs)
                         (if (equal phase 4) 0 1))
                  (equal (fq468-projection-find-scan-registers response outs)
                         (fq468-projection-find-scan-registers k outs))
                  (fq468-projection-find-scan-registers-defined-p response outs)
                  (equal (fq468-projection-find-pin 'response-seen response outs) 1)
                  (equal (fq468-projection-find-pin 'response-fault-seen response outs)
                         (if (fq468-shift-fault raw (- candidate exp)) 1 0))
                  (equal (fq468-projection-find-pin 'response-word-seen response outs)
                         (fq468-shift-word raw (- candidate exp))))))
  :hints (("Goal"
           :use (fq468-g50-projection-find-or-write-read-enters-issue-and-holds-the-scan
                 (:instance fq468-g50-projection-record-read-loads-the-watched-slot
                    (slot (fq468-projection-find-pin 'scan-seen k (fq468-outputs envs initst))))
                 (:instance fq468-projection-guarded-read-and-shift-present-the-row-response
                    (record (fq468-projection-record-slot
                             (fq468-projection-find-pin 'scan-seen k (fq468-outputs envs initst))
                             k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-find-row-clocks fq468-projection-find-scan-registers-defined-p)
                           (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-pin fq468-projection-shifter-pin fq468-projection-shifter-idle-p
                            fq468-projection-shift-step-clock fq468-projection-shift-clock-window
                            fq468-projection-find-scan-registers fq468-projection-record-slot
                            fq468-projection-record-ram-pin acl2::nrm-record-raw acl2::nrm-record-exponent
                            fq468-shift-fault fq468-shift-word logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-packed-record-and-candidate-have-signed-operands
  (and (signed-byte-p 50 (acl2::nrm-record-raw record))
       (signed-byte-p 8 (acl2::nrm-record-exponent record))
       (integerp (logext 8 candidate)))
  :hints (("Goal" :in-theory (enable acl2::nrm-record-raw acl2::nrm-record-exponent)))))

(defthm fq468-g50-projection-find-row-checks-the-exact-rounded-scalar
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq468-projection-find-pin 'scan-seen k outs))
         (rows (fq468-projection-find-pin 'rows-seen k outs))
         (bits (fq468-projection-find-pin 'candidate-seen k outs))
         (candidate (logext 8 bits))
         (record (fq468-projection-record-slot slot k outs))
         (raw (acl2::nrm-record-raw record))
         (exp (acl2::nrm-record-exponent record))
         (after (+ 12 k)))
    (implies (and (fq468-projection-find-row-clocks k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 4)
                  (< slot rows) (<= rows 682)
                  (unsigned-byte-p 58 record)
                  (<= -32 candidate) (<= candidate 31) (<= exp 31)
                  (<= -62 (- candidate exp))
                  (<= (fq468-projection-record-fit-exponent record) candidate))
             (and (equal (fq468-projection-find-state after outs)
                         (fq468-projection-find-evaluate-row
                          rows slot candidate (fq468-projection-find-pin 'all-fit-seen k outs)
                          (acl2::ssv-rne-shift raw (- candidate exp))))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-reads-and-aligns-its-physical-record
                 (:instance fq468-projection-find-scan-register-tuple-identifies-its-fields
                    (k (+ 10 k)) (outs (fq468-outputs envs initst))
                    (tuple (fq468-projection-find-scan-registers k (fq468-outputs envs initst))))
                 (:instance fq468-projection-alignment-within-shift-limit-rounds-exactly
                    (raw (acl2::nrm-record-raw
                          (fq468-projection-record-slot
                           (fq468-projection-find-pin 'scan-seen k (fq468-outputs envs initst))
                           k (fq468-outputs envs initst))))
                    (exp (acl2::nrm-record-exponent
                          (fq468-projection-record-slot
                           (fq468-projection-find-pin 'scan-seen k (fq468-outputs envs initst))
                           k (fq468-outputs envs initst))))
                    (cand (logext 8 (fq468-projection-find-pin 'candidate-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-projection-find-consumes-the-fault-free-rounded-row (k (+ 10 k)))
                 (:instance fq468-g50-projection-qualified-response-clock-retires-shifter (k (+ 10 k))))
           :in-theory (e/d (fq468-projection-find-row-clocks fq468-projection-find-scan-registers
                            fq468-projection-find-scan-registers-defined-p fq468-projection-record-fit-exponent)
                           (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-pin fq468-projection-shifter-pin fq468-projection-shifter-idle-p
                            fq468-projection-shift-step-clock fq468-projection-shift-clock-window
                            fq468-projection-find-evaluate-row fq468-projection-find-state
                            fq468-projection-record-slot acl2::nrm-record-raw acl2::nrm-record-exponent
                            acl2::nrm-fit-length acl2::nrm-first-fit acl2::ssv-rne-shift
                            fq468-shift-fault fq468-shift-word logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
