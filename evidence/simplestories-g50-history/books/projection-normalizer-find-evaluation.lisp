(in-package "SV")

(include-book "projection-normalizer-find-state-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-find-state (k outs)
  (list (fq468-projection-find-pin 'phase-seen k outs)
        (fq468-projection-find-pin 'rows-seen k outs)
        (fq468-projection-find-pin 'scan-seen k outs)
        (logext 8 (fq468-projection-find-pin 'candidate-seen k outs))
        (fq468-projection-find-pin 'all-fit-seen k outs)
        (fq468-projection-find-pin 'fault-seen k outs)))

(defund fq468-projection-find-evaluate-row (rows slot candidate all-fit rounded)
  (let* ((fits (acl2::ssv-i16-p rounded))
         (last (equal (+ 1 slot) rows))
         (complete (and last fits (equal all-fit 1)))
         (failed (and last (not complete) (equal candidate 31)))
         (retry (and last (not complete) (not failed))))
    (list (cond (complete 7) (failed 15) (t 4))
          rows
          (if last 0 (+ 1 slot))
          (if retry (+ 1 candidate) candidate)
          (cond (retry 1) (fits all-fit) (t 0))
          (if failed 1 0))))

(local (defthm fq468-projection-find-advanced-slot-fits-the-scan-register
  (implies (and (unsigned-byte-p 10 slot) (< slot 682))
           (unsigned-byte-p 10 (+ 1 slot)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

(local (defthm fq468-projection-find-retry-candidate-decodes-without-wrap
  (implies (and (integerp candidate) (<= -32 candidate) (< candidate 31))
           (equal (logext 8 (loghead 8 (+ 1 candidate))) (+ 1 candidate)))
  :hints (("Goal" :in-theory (e/d (bitops::cancel-loghead-under-logext acl2::logext-identity
                                  signed-byte-p integer-range-p)
                                 (logext loghead))))))

(defthm fq468-g50-projection-find-consumes-the-fault-free-rounded-row
  (let* ((outs (fq468-outputs envs initst))
         (candidate (logext 8 (fq468-projection-find-pin 'candidate-seen k outs)))
         (slot (fq468-projection-find-pin 'scan-seen k outs))
         (rows (fq468-projection-find-pin 'rows-seen k outs))
         (word (fq468-projection-find-pin 'response-word-seen k outs))
         (after (+ 2 k)))
    (implies (and (fq468-projection-fit-live-clock k envs outs)
                  (fq468-projection-find-scan-registers-defined-p k outs)
                  (equal (fq468-projection-find-pin 'phase-seen k outs) 6)
                  (<= rows 682) (< slot rows)
                  (<= -32 candidate) (<= candidate 31)
                  (equal (fq468-projection-find-pin 'client-seen k outs) 0)
                  (equal (fq468-projection-find-pin 'response-seen k outs) 1)
                  (equal (fq468-projection-find-pin 'response-fault-seen k outs) 0)
                  (unsigned-byte-p 64 word))
             (and (equal (fq468-projection-find-pin 'response-ready k outs) 1)
                  (equal (fq468-projection-find-state after outs)
                         (fq468-projection-find-evaluate-row
                          rows slot candidate (fq468-projection-find-pin 'all-fit-seen k outs) (logext 64 word)))
                  (fq468-projection-find-scan-registers-defined-p after outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-find-response-updates-the-candidate-or-enters-write
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-fit-live-clock
                            fq468-projection-find-scan-registers-defined-p fq468-projection-find-state
                            fq468-projection-find-evaluate-row acl2::ssv-i16-p
                            fq468-projection-fit-pin fq468-projection-find-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-find-clock-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map
                            acl2::logext-identity
                            bitops::unsigned-byte-p-of-loghead)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take loghead logext unsigned-byte-p signed-byte-p
                             bitops::cancel-loghead-under-logext
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
