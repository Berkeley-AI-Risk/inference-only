(in-package "SV")

(include-book "projection-normalizer-shift-limit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "projection-normalizer-write-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-find-model-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(local (defthm fq468-projection-write-narrowing-preserves-the-encoded-result
  (and (implies (integerp word) (equal (loghead 16 (logext 64 word)) (loghead 16 word)))
       (implies (unsigned-byte-p 8 bits) (equal (loghead 8 (logext 8 bits)) bits)))
  :hints (("Goal" :in-theory (e/d (bitops::cancel-logext-under-loghead acl2::loghead-identity)
                                 (loghead logext unsigned-byte-p))))))

(local (defthm fq468-projection-write-response-installs-the-signed-result
  (let* ((outs (fq468-outputs envs initst))
         (rows (fq468-projection-find-pin 'rows-seen k outs))
         (slot (fq468-projection-find-pin 'scan-seen k outs))
         (candidate (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)))
         (all-fit (fq468-projection-find-pin 'all-fit-seen k outs))
         (word (fq468-projection-find-pin 'response-word-seen k outs))
         (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-shift-step-clock k envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 6)
                  (< 0 rows) (< slot rows)
                  (equal (fq468-projection-find-pin 'client-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'response-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'response-fault-seen k outs) 0)
                  (equal (fq468-projection-shifter-pin 'response-mode k outs) 5)
                  (unsigned-byte-p 64 word) (equal (logext 64 word) rounded)
                  (acl2::ssv-i16-p rounded))
             (and (equal (fq468-projection-find-state after outs) (list 9 rows slot candidate all-fit 0))
                  (equal (fq468-projection-written-result after outs)
                         (list slot (loghead 16 rounded) (loghead 8 candidate) (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-projection-written-result-defined-p after outs)
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-write-alignment-installs-the-physical-result
                 fq468-g50-projection-qualified-response-clock-retires-shifter
                 (:instance fq468-projection-write-narrowing-preserves-the-encoded-result
                   (word (fq468-projection-find-pin 'response-word-seen k (fq468-outputs envs initst)))
                   (bits (fq468-projection-find-pin 'candidate-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-find-state fq468-projection-find-scan-registers
                            fq468-projection-find-scan-registers-defined-p)
                           (fq468-outputs fq468-projection-fit-live-clock fq468-projection-shift-step-clock
                            fq468-projection-find-pin fq468-projection-shifter-pin fq468-projection-shifter-idle-p
                            fq468-projection-written-result fq468-projection-written-result-defined-p
                            fq468-projection-write-narrowing-preserves-the-encoded-result
                            acl2::ssv-i16-p loghead logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-write-alignment-operands-have-the-signed-widths
  (and (signed-byte-p 50 (acl2::nrm-record-raw word))
       (signed-byte-p 8 (acl2::nrm-record-exponent word))
       (integerp (logext 8 bits))
       (unsigned-byte-p 64 (fq468-shift-word value amount)))
  :hints (("Goal" :in-theory (e/d (acl2::nrm-record-raw acl2::nrm-record-exponent fq468-shift-word
                                   bitops::unsigned-byte-p-of-loghead)
                                  (loghead logext fq468-shift-fault fq468-rne-right ash unsigned-byte-p))))))

(defthm fq468-g50-projection-write-row-installs-the-rounded-physical-record
  (let* ((outs (fq468-outputs envs initst))
         (word (fq468-projection-record-slot slot k outs))
         (value (acl2::nrm-record-raw word)) (exponent (acl2::nrm-record-exponent word))
         (rounded (acl2::ssv-rne-shift value (- candidate exponent)))
         (after (+ 12 k)))
    (implies (and (fq468-projection-find-row-clocks k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-state k outs) (list 7 rows slot candidate all-fit 0))
                  (< slot rows) (<= rows 682) (unsigned-byte-p 58 word)
                  (<= -32 candidate) (<= candidate 31)
                  (<= exponent 31) (<= -62 (- candidate exponent))
                  (<= (fq468-projection-record-fit-exponent word) candidate)
                  (acl2::ssv-i16-p rounded))
             (and (equal (fq468-projection-find-state after outs) (list 9 rows slot candidate all-fit 0))
                  (equal (fq468-projection-written-result after outs)
                         (list slot (loghead 16 rounded) (loghead 8 candidate) (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-projection-written-result-defined-p after outs)
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-reads-and-aligns-its-physical-record
                 (:instance fq468-projection-write-response-installs-the-signed-result
                    (k (+ 10 k))
                    (rounded (acl2::ssv-rne-shift
                              (acl2::nrm-record-raw (fq468-projection-record-slot slot k (fq468-outputs envs initst)))
                              (- candidate (acl2::nrm-record-exponent
                                             (fq468-projection-record-slot slot k (fq468-outputs envs initst)))))))
                 (:instance fq468-projection-find-scan-register-tuple-identifies-its-fields
                    (k (+ 10 k)) (outs (fq468-outputs envs initst))
                    (tuple (fq468-projection-find-scan-registers k (fq468-outputs envs initst))))
                 (:instance fq468-projection-alignment-within-shift-limit-rounds-exactly
                    (raw (acl2::nrm-record-raw (fq468-projection-record-slot slot k (fq468-outputs envs initst))))
                    (exp (acl2::nrm-record-exponent (fq468-projection-record-slot slot k (fq468-outputs envs initst))))
                    (cand candidate)))
           :in-theory (e/d (fq468-projection-find-row-clocks fq468-projection-find-state
                            fq468-projection-find-scan-registers fq468-projection-find-scan-registers-defined-p
                            fq468-projection-record-fit-exponent)
                           (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-pin fq468-projection-shifter-pin fq468-projection-shifter-idle-p
                            fq468-projection-shift-step-clock fq468-projection-shift-clock-window
                            fq468-projection-record-slot fq468-projection-written-result
                            fq468-projection-written-result-defined-p acl2::nrm-record-raw acl2::nrm-record-exponent
                            acl2::nrm-first-fit acl2::nrm-fit-length fq468-shift-fault fq468-shift-word
                            acl2::ssv-i16-p acl2::ssv-rne-shift loghead logext unsigned-byte-p signed-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defun fq468-projection-write-index-induction (slot values exps)
  (if (or (zp slot) (endp values))
      (list slot values exps)
    (fq468-projection-write-index-induction (1- slot) (cdr values) (cdr exps)))))

(local (defthm fq468-projection-every-fitting-row-has-a-legal-rounded-mantissa
  (implies (and (natp slot) (< slot (len values)) (acl2::nrm-rows-p values exps)
                (integerp candidate) (acl2::ssv-fits values exps candidate))
           (acl2::ssv-i16-p (acl2::ssv-rne-shift (nth slot values) (- candidate (nth slot exps)))))
  :hints (("Goal"
           :induct (fq468-projection-write-index-induction slot values exps)
           :in-theory (e/d (acl2::nrm-rows-p acl2::ssv-fits nth)
                            (acl2::ssv-rne-shift acl2::ssv-i16-p signed-byte-p))))
  :rule-classes nil))

(local (defthm fq468-projection-model-write-mantissa-is-the-rounded-record
  (let* ((scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (word (fq468-projection-latest-input-word records slot))
         (value (acl2::nrm-record-raw word)) (exponent (acl2::nrm-record-exponent word))
         (rounded (acl2::ssv-rne-shift value (- candidate exponent))))
    (implies (and (natp slot) (natp rows) (< slot rows) (integerp candidate)
                  (acl2::ssv-fits values exps candidate))
             (and (acl2::ssv-i16-p rounded)
                  (equal (nth slot (acl2::ssv-mantissas values exps candidate)) rounded))))
  :hints (("Goal"
           :use ((:instance fq468-projection-model-scalar-rows-have-the-frame-length-and-types
                    (count rows) (slot 0))
                 (:instance fq468-projection-model-scalar-row-decodes-its-indexed-word
                    (count rows) (slot 0) (i slot))
                 (:instance fq468-projection-every-fitting-row-has-a-legal-rounded-mantissa
                    (values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance acl2::nrm-mantissa-at-row
                    (acl2::i slot) (acl2::e candidate)
                    (acl2::values (strip-cars (fq468-projection-model-scalar-rows rows 0 records)))
                    (acl2::exps (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records))))
                 (:instance acl2::nrm-rne-shift-ref-is-the-specification
                    (acl2::value (acl2::nrm-record-raw (fq468-projection-latest-input-word records slot)))
                    (acl2::shift (- candidate (acl2::nrm-record-exponent
                                               (fq468-projection-latest-input-word records slot))))))
           :in-theory (e/d (acl2::nrm-rne-shift-ref)
                           (fq468-projection-model-scalar-rows fq468-projection-latest-input-word
                            acl2::nrm-record-raw acl2::nrm-record-exponent acl2::nrm-rows-p
                            acl2::ssv-fits acl2::ssv-rne-shift acl2::ssv-i16-p acl2::ssv-mantissas
                            acl2::ssv-clip acl2::nrm-mantissa-at-row acl2::nrm-rne-shift-ref-is-the-specification
                            ash loghead logtail logbitp nth strip-cars strip-cdrs))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-write-row-offers-the-indexed-model-mantissa
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (after (+ 12 k)))
    (implies (and (natp k) (natp slot) (posp rows) (< slot rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-find-row-clocks k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-state k outs) (list 7 rows slot candidate all-fit 0))
                  (fq468-projection-ram-holds-model-slots rows k records outs)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (acl2::ssv-fits values exps candidate))
             (and (equal (fq468-projection-find-state after outs) (list 9 rows slot candidate all-fit 0))
                  (equal (fq468-projection-written-result after outs)
                         (list slot (loghead 16 (nth slot (acl2::ssv-mantissas values exps candidate)))
                               (loghead 8 candidate) (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-projection-written-result-defined-p after outs)
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-write-row-installs-the-rounded-physical-record
                 fq468-projection-model-write-mantissa-is-the-rounded-record
                 (:instance fq468-projection-find-model-ram-supplies-its-indexed-word
                    (count rows) (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-find-domain-covers-each-model-slot (count rows))
                 (:instance fq468-g50-projection-find-pass-keeps-the-entire-model-frame
                    (count rows) (slots 1)))
           :expand ((fq468-projection-find-pass-clocks 1 k envs (fq468-outputs envs initst))
                    (fq468-projection-find-pass-clocks 0 k envs (fq468-outputs envs initst)))
           :in-theory (disable fq468-outputs fq468-projection-find-state fq468-projection-written-result
                               fq468-projection-written-result-defined-p fq468-projection-model-scalar-rows
                               fq468-projection-latest-input-word fq468-projection-record-slot
                               fq468-projection-record-fit-exponent fq468-projection-find-row-clocks
                               fq468-projection-find-scan-registers-defined-p fq468-projection-shifter-idle-p
                               fq468-projection-ram-holds-model-slots fq468-projection-find-words-in-shift-domain
                               acl2::nrm-record-raw acl2::nrm-record-exponent acl2::ssv-fits acl2::ssv-rne-shift
                               acl2::ssv-mantissas acl2::ssv-i16-p loghead nth strip-cars strip-cdrs unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
