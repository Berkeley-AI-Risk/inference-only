(in-package "SV")

(include-book "kv-persisted-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-ledger" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-kv-last-write-and-pending-owner-observe-the-same-registers
  (and (equal (fq468-kv-write-calendar-pin 'next-state k outs)
              (fq468-kv-persisted-owner-pin 'phase-seen k outs))
       (equal (fq468-kv-write-calendar-pin 'next-persisted k outs)
              (fq468-kv-persisted-owner-pin 'persisted-seen k outs))
       (equal (fq468-kv-write-calendar-pin 'next-layer k outs)
              (fq468-kv-persisted-owner-pin 'layer-seen k outs))
       (equal (fq468-kv-write-calendar-pin 'next-position k outs)
              (fq468-kv-persisted-owner-pin 'position-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-write-calendar-pin fq468-kv-persisted-owner-pin
                            fq468-projection-tile-pin fq468-frame-buffer-pin
                            fq468-kv-write-calendar-ports-fsm-output-map
                            fq468-kv-persisted-owner-ports-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-cache-write-entering-pending-preserves-its-owner
  (let* ((outs (fq468-outputs envs initst)) (after (+ 2 k)))
    (implies (and (fq468-kv-write-native-ledger-clock layer position k envs outs)
                  (equal (fq468-kv-persisted-owner-pin 'phase-seen after outs) 4))
             (and (equal (fq468-kv-persisted-owner-pin 'persisted-seen after outs) 1)
                  (equal (fq468-kv-persisted-owner-pin 'layer-seen after outs) layer)
                  (equal (fq468-kv-persisted-owner-pin 'position-seen after outs) position))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-clock-advances-only-the-issued-or-completed-word
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-kv-last-write-and-pending-owner-observe-the-same-registers
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-kv-write-native-ledger-clock fq468-kv-write-native-ledger-view
                            fq468-kv-write-calendar-pin fq468-clock fq468-outputs
                            fq468-kv-write-calendar-ports-fsm-output-map fq468-projection-tile-pin
                            unsigned-byte-p integer-range-p)
                           ((tau-system) fq468-kv-write-native-typed-clock fq468-kv-write-native-pin
                            fq468-kv-persisted-owner-pin fsm-eval g50-candidate-board-fsm
                            lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-final-cache-write-establishes-the-persisted-owner
  (let* ((outs (fq468-outputs envs initst))
         (end (+ k (* 2 n))))
    (implies (and (natp k) (posp n)
                  (fq468-kv-write-native-ledger-window n k layer position envs outs)
                  (equal (fq468-kv-persisted-owner-pin 'phase-seen end outs) 4))
             (equal (fq468-kv-persisted-owner end outs)
                    (list 1 layer position (fq468-kv-persisted-owner-pin 'prefix-seen end outs)))))
  :hints (("Goal"
           :induct (fq468-kv-write-native-ledger-window n k layer position envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-write-native-ledger-clock
                               fq468-kv-persisted-owner fq468-kv-persisted-owner-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-cache-write-entering-pending-preserves-its-owner
           :in-theory (enable fq468-kv-persisted-owner)
           :do-not-induct t))
  :rule-classes nil)
