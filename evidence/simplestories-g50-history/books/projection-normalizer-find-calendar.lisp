(in-package "SV")

(include-book "projection-normalizer-find-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-sweep" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-projection-find-pass-clocks (slots k envs outs)
  (if (zp slots)
      t
    (and (fq468-projection-find-pass-clocks (1- slots) k envs outs)
         (fq468-projection-find-row-clocks (+ k (* 12 (1- slots))) envs outs))))

(local (defthm fq468-projection-find-row-clocks-hold-a-known-record
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-projection-record-slot watched k outs)))
    (implies (and (fq468-projection-find-row-clocks k envs outs)
                  (unsigned-byte-p 10 watched) (< watched 682) (integerp before))
             (equal (fq468-projection-record-slot watched (+ 12 k) outs) before)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-fit-clock-preserves-a-known-record (slot watched))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 2 k)))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 4 k)))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 6 k)))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 8 k)))
                 (:instance fq468-g50-projection-fit-clock-preserves-a-known-record
                   (slot watched) (k (+ 10 k))))
           :in-theory (e/d (fq468-projection-find-row-clocks)
                           (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-record-slot fq468-projection-shift-step-clock
                            fq468-projection-shift-clock-window unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-find-pass-retains-each-captured-slot
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-projection-record-slot watched k outs)))
    (implies (and (natp slots) (natp k) (unsigned-byte-p 10 watched) (< watched 682)
                  (integerp before) (fq468-projection-find-pass-clocks slots k envs outs))
             (equal (fq468-projection-record-slot watched (+ k (* 12 slots)) outs) before)))
  :hints (("Goal"
           :induct (fq468-projection-find-pass-clocks slots k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-find-row-clocks
                               fq468-projection-record-slot unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-find-row-clocks-hold-a-known-record
                   (k (+ k (* 12 (1- slots))))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-find-model-ram-supplies-its-indexed-word
  (let ((word (fq468-projection-latest-input-word records slot)))
    (implies (and (natp slot) (natp count) (< slot count)
                  (fq468-projection-ram-holds-model-slots count k records outs))
             (and (unsigned-byte-p 58 word)
                  (equal (fq468-projection-record-slot slot k outs) word))))
  :hints (("Goal"
           :induct (fq468-projection-ram-holds-model-slots count k records outs)
           :in-theory (disable fq468-projection-latest-input-word
                               fq468-projection-record-slot unsigned-byte-p)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-projection-find-countdown-address-fits-its-physical-width
  (implies (and (posp count) (<= count 682))
           (and (unsigned-byte-p 10 (1- count)) (< (1- count) 682)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))
  :rule-classes nil))

(defthm fq468-g50-projection-find-pass-keeps-the-entire-model-frame
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp slots) (natp count) (<= count 682) (natp k)
                  (fq468-projection-ram-holds-model-slots count k records outs)
                  (fq468-projection-find-pass-clocks slots k envs outs))
             (fq468-projection-ram-holds-model-slots count (+ k (* 12 slots)) records outs)))
  :hints (("Goal"
           :induct (fq468-projection-select-model-state count count records)
           :in-theory (disable fq468-outputs fq468-projection-find-pass-clocks
                               fq468-projection-record-slot fq468-projection-latest-input-word
                               unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-projection-find-countdown-address-fits-its-physical-width
                 (:instance fq468-g50-projection-find-pass-retains-each-captured-slot
                   (watched (1- count))))
           :do-not-induct t))
  :rule-classes nil)
