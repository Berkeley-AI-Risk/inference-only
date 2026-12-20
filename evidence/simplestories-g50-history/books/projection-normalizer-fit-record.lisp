(in-package "SV")

(include-book "projection-normalizer-fit-pipeline" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-record-ram-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-fit-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-normalizer-fit-pipeline-fsm-output-map) key k outs))

(defund fq468-projection-fit-live-clock (k envs outs)
  (let ((rise (+ 1 k)) (after (+ 2 k))
        (cycles (fq468-projection-fit-pin 'cycles-seen k outs)))
    (and (fq468-clock (fq468-projection-normalizer-fit-pipeline-fsm-constraints) k envs outs)
         (equal (fq468-projection-fit-pin 'reset-seen k outs) 1)
         (equal (fq468-projection-fit-pin 'rise-reset-seen rise outs) 1)
         (equal (fq468-projection-fit-pin 'after-reset-seen after outs) 1)
         (equal (fq468-projection-fit-pin 'clear-seen k outs) 0)
         (equal (fq468-projection-fit-pin 'rise-clear-seen rise outs) 0)
         (equal (fq468-projection-fit-pin 'lock-seen k outs) 1)
         (equal (fq468-projection-fit-pin 'rise-lock-seen rise outs) 1)
         (equal (fq468-projection-fit-pin 'upstream-seen k outs) 0)
         (equal (fq468-projection-fit-pin 'fault-seen k outs) 0)
         (equal (fq468-projection-fit-pin 'start-seen k outs) 0)
         (equal (fq468-projection-fit-pin 'valid-seen k outs) 0)
         (unsigned-byte-p 32 cycles) (< cycles 1999999))))

(local (defthm fq468-projection-fit-and-record-ram-use-the-same-read-latch
  (equal (fq468-projection-fit-pin 'record-seen k outs)
         (fq468-projection-record-ram-pin 'next-read k outs))
  :hints (("Goal" :in-theory (e/d (fq468-projection-fit-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                                  fq468-projection-normalizer-fit-pipeline-fsm-output-map
                                  fq468-projection-normalizer-record-ram-fsm-output-map)
                                 (lhs-eval-zx lhs-eval-zx-of-cons nth))))))

(defthm fq468-g50-projection-select-read-enables-the-record-and-enters-decode
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (equal (fq468-projection-fit-pin 'phase-seen k outs) 2))
             (and (equal (fq468-projection-record-ram-pin 'read-seen k outs) 1)
                  (equal (fq468-projection-fit-pin 'phase-seen (+ 2 k) outs) 11))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-normalizer-starts-fit-decode-on-a-select-read
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-fit-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-record-ram-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            acl2::take-of-1 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-record-fit-exponent (record)
  (let ((raw (acl2::nrm-record-raw record)))
    (acl2::nrm-first-fit (acl2::nrm-fit-length raw)
                         (acl2::nrm-record-exponent record)
                         (if (equal raw 0) 1 0))))

(defthm fq468-g50-projection-decoded-fit-record-supplies-its-exponent
  (let* ((outs (fq468-outputs envs initst))
         (record (fq468-projection-record-ram-pin 'next-read k outs)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-live-clock (+ 2 k) envs outs)
                  (equal (fq468-projection-fit-pin 'phase-seen k outs) 11)
                  (unsigned-byte-p 58 record))
             (and (equal (fq468-projection-fit-pin 'phase-seen (+ 2 k) outs) 12)
                  (equal (fq468-projection-fit-pin 'phase-seen (+ 4 k) outs) 3)
                  (equal (fq468-projection-fit-pin 'zero-seen (+ 4 k) outs)
                         (if (equal (acl2::nrm-record-raw record) 0) 1 0))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'first-seen (+ 4 k) outs))
                  (equal (logext 8 (fq468-projection-fit-pin 'first-seen (+ 4 k) outs))
                         (fq468-projection-record-fit-exponent record)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-normalizer-decodes-the-scanned-fit-record
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-projection-normalizer-computes-the-scanned-fit-exponent
                    (base-cycle (+ 2 k)) (base-cycle+1 (+ 3 k)) (base-cycle+2 (+ 4 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-fit-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            fq468-projection-normalizer-record-ram-fsm-output-map
                            fq468-projection-record-fit-exponent)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p logext acl2::nrm-fit-length acl2::nrm-first-fit
                            acl2::nrm-record-raw acl2::nrm-record-exponent
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            acl2::take-of-1 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-select-scan-computes-the-fit-exponent-of-its-physical-record
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq468-projection-record-ram-pin 'scan-seen k outs))
         (record (fq468-projection-record-slot slot k outs)))
    (implies (and (unsigned-byte-p 10 slot) (< slot 682)
                  (unsigned-byte-p 58 record)
                  (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs)
                  (equal (fq468-projection-fit-pin 'phase-seen k outs) 2)
                  (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-fit-live-clock (+ 2 k) envs outs)
                  (fq468-projection-fit-live-clock (+ 4 k) envs outs))
             (and (equal (fq468-projection-fit-pin 'phase-seen (+ 6 k) outs) 3)
                  (equal (fq468-projection-fit-pin 'zero-seen (+ 6 k) outs)
                         (if (equal (acl2::nrm-record-raw record) 0) 1 0))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'first-seen (+ 6 k) outs))
                  (equal (logext 8 (fq468-projection-fit-pin 'first-seen (+ 6 k) outs))
                         (fq468-projection-record-fit-exponent record)))))
  :hints (("Goal"
           :use (fq468-g50-projection-select-read-enables-the-record-and-enters-decode
                 (:instance fq468-g50-projection-decoded-fit-record-supplies-its-exponent (k (+ 2 k)))
                 (:instance fq468-g50-projection-record-read-loads-the-watched-slot
                   (slot (fq468-projection-record-ram-pin 'scan-seen k (fq468-outputs envs initst)))))
           :in-theory (disable fq468-outputs fq468-clock fq468-projection-fit-live-clock
                               fq468-projection-record-ram-pin fq468-projection-record-slot
                               fq468-projection-fit-pin fq468-projection-record-fit-exponent
                               acl2::nrm-record-raw logext unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
