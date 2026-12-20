(in-package "SV")

(include-book "projection-normalizer-write-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-write-result-clock (k ready envs outs)
  (and (fq468-projection-fit-live-clock k envs outs)
       (fq468-projection-shift-step-clock k envs outs)
       (equal (fq468-projection-write-pin 'ready-seen k outs) ready)))

(defund fq468-projection-write-offer (rows slot candidate all-fit mantissa k records outs)
  (and (equal (fq468-projection-find-state k outs) (list 9 rows slot candidate all-fit 0))
       (equal (fq468-projection-written-result k outs)
              (list slot (loghead 16 mantissa) (loghead 8 candidate) (if (equal (+ 1 slot) rows) 1 0)))
       (fq468-projection-written-result-defined-p k outs)
       (fq468-projection-find-scan-registers-defined-p k outs)
       (fq468-projection-shifter-idle-p k outs)
       (fq468-projection-ram-holds-model-slots rows k records outs)))

(local (defthm fq468-projection-countdown-write-address-is-legal
  (implies (and (posp count) (<= count 682))
           (and (unsigned-byte-p 10 (1- count)) (< (1- count) 682)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))
  :rule-classes nil))

(local (defthm fq468-g50-projection-result-clock-preserves-the-captured-model-ram
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp count) (<= count 682)
                  (fq468-projection-ram-holds-model-slots count k records outs)
                  (fq468-projection-fit-live-clock k envs outs))
             (fq468-projection-ram-holds-model-slots count (+ 2 k) records outs)))
  :hints (("Goal"
           :induct (fq468-projection-ram-holds-model-slots count k records (fq468-outputs envs initst))
           :in-theory (e/d (fq468-projection-ram-holds-model-slots)
                           (fq468-outputs fq468-projection-fit-live-clock
                            fq468-projection-record-slot fq468-projection-latest-input-word unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-projection-countdown-write-address-is-legal
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record (slot (1- count))))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-modeled-result-clock-holds-or-retires-its-offer
  (let* ((outs (fq468-outputs envs initst)) (after (+ 2 k)))
    (implies (and (natp slot) (posp rows) (< slot rows) (<= rows 682) (unsigned-byte-p 1 ready)
                  (fq468-projection-write-offer rows slot candidate all-fit mantissa k records outs)
                  (fq468-projection-write-result-clock k ready envs outs))
             (and (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) ready)
                  (equal (fq468-projection-written-result k outs)
                         (list slot (loghead 16 mantissa) (loghead 8 candidate) (if (equal (+ 1 slot) rows) 1 0)))
                  (if (equal ready 0)
                      (fq468-projection-write-offer rows slot candidate all-fit mantissa after records outs)
                    (and (equal (fq468-projection-find-state after outs)
                                (if (equal (+ 1 slot) rows) (list 10 rows slot candidate all-fit 0)
                                  (list 7 rows (+ 1 slot) candidate all-fit 0)))
                         (fq468-projection-find-scan-registers-defined-p after outs)
                         (fq468-projection-shifter-idle-p after outs)
                         (fq468-projection-ram-holds-model-slots rows after records outs))))))
  :hints (("Goal"
           :use (fq468-g50-projection-qualified-result-clock-holds-or-transfers
                 fq468-g50-projection-qualified-no-issue-clock-preserves-idle-shifter
                 (:instance fq468-g50-projection-result-clock-preserves-the-captured-model-ram (count rows)))
           :in-theory (e/d (fq468-projection-write-offer fq468-projection-write-result-clock
                            fq468-projection-find-state fq468-projection-written-result)
                           (fq468-outputs fq468-projection-fit-live-clock fq468-projection-shift-step-clock
                            fq468-projection-find-pin fq468-projection-write-pin fq468-projection-shifter-idle-p
                            fq468-projection-find-scan-registers-defined-p fq468-projection-written-result-defined-p
                            fq468-projection-ram-holds-model-slots loghead logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-write-stall-window (stalls k envs outs)
  (if (zp stalls)
      t
    (and (fq468-projection-write-result-clock k 0 envs outs)
         (fq468-projection-write-stall-window (1- stalls) (+ 2 k) envs outs))))

(local (defthm fq468-g50-projection-modeled-offer-survives-stalls
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp stalls) (natp slot) (posp rows) (< slot rows) (<= rows 682)
                  (fq468-projection-write-offer rows slot candidate all-fit mantissa k records outs)
                  (fq468-projection-write-stall-window stalls k envs outs))
             (fq468-projection-write-offer rows slot candidate all-fit mantissa (+ k (* 2 stalls)) records outs)))
  :hints (("Goal"
           :induct (fq468-projection-write-stall-window stalls k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-write-offer fq468-projection-write-result-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-projection-modeled-result-clock-holds-or-retires-its-offer (ready 0)))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-projection-write-row-clocks (stalls k envs outs)
  (let ((offer (+ k 12)))
    (and (fq468-projection-find-row-clocks k envs outs)
         (fq468-projection-write-stall-window stalls offer envs outs)
         (fq468-projection-write-result-clock (+ offer (* 2 stalls)) 1 envs outs))))

(defthm fq468-g50-projection-modeled-write-row-retires-its-indexed-mantissa
  (let* ((outs (fq468-outputs envs initst))
         (scalars (fq468-projection-model-scalar-rows rows 0 records))
         (values (strip-cars scalars)) (exps (strip-cdrs scalars))
         (mantissa (nth slot (acl2::ssv-mantissas values exps candidate)))
         (accept (+ k 12 (* 2 stalls))) (after (+ 2 accept)))
    (implies (and (natp k) (natp stalls) (natp slot) (posp rows) (< slot rows) (<= rows 682)
                  (integerp candidate) (<= -32 candidate) (<= candidate 31)
                  (fq468-projection-write-row-clocks stalls k envs outs)
                  (fq468-projection-shifter-idle-p k outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-state k outs) (list 7 rows slot candidate all-fit 0))
                  (fq468-projection-ram-holds-model-slots rows k records outs)
                  (fq468-projection-find-words-in-shift-domain rows records candidate)
                  (acl2::ssv-fits values exps candidate))
             (and (equal (fq468-projection-write-pin 'result-valid accept outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen accept outs) 1)
                  (equal (fq468-projection-written-result accept outs)
                         (list slot (loghead 16 mantissa) (loghead 8 candidate) (if (equal (+ 1 slot) rows) 1 0)))
                  (equal (fq468-projection-find-state after outs)
                         (if (equal (+ 1 slot) rows) (list 10 rows slot candidate all-fit 0)
                           (list 7 rows (+ 1 slot) candidate all-fit 0)))
                  (fq468-projection-find-scan-registers-defined-p after outs)
                  (fq468-projection-shifter-idle-p after outs)
                  (fq468-projection-ram-holds-model-slots rows after records outs))))
  :hints (("Goal"
           :use (fq468-g50-projection-write-row-offers-the-indexed-model-mantissa
                 (:instance fq468-g50-projection-modeled-offer-survives-stalls
                   (k (+ 12 k)) (mantissa (nth slot (acl2::ssv-mantissas
                    (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                    (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)) candidate))))
                 (:instance fq468-g50-projection-modeled-result-clock-holds-or-retires-its-offer
                   (k (+ k 12 (* 2 stalls))) (ready 1) (mantissa (nth slot (acl2::ssv-mantissas
                    (strip-cars (fq468-projection-model-scalar-rows rows 0 records))
                    (strip-cdrs (fq468-projection-model-scalar-rows rows 0 records)) candidate)))))
           :in-theory (e/d (fq468-projection-write-row-clocks fq468-projection-write-offer)
                           (fq468-outputs fq468-projection-find-row-clocks fq468-projection-write-stall-window
                            fq468-projection-write-result-clock fq468-projection-write-pin
                            fq468-projection-written-result fq468-projection-written-result-defined-p
                            fq468-projection-find-state fq468-projection-find-scan-registers-defined-p
                            fq468-projection-shifter-idle-p fq468-projection-ram-holds-model-slots
                            fq468-projection-find-words-in-shift-domain fq468-projection-model-scalar-rows
                            acl2::ssv-fits acl2::ssv-mantissas loghead nth strip-cars strip-cdrs))
           :do-not-induct t))
  :rule-classes nil)
