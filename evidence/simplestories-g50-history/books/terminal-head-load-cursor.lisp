(in-package "SV")

(include-book "terminal-head-child-start-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-load-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-relay-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-load-cursors (row phase exponent k outs)
  (let ((shell (fq468-head-start-shell-fsm-output-map))
        (dp (fq468-head-start-datapath-fsm-output-map))
        (job (fq468-terminal-head-job-fsm-output-map)))
    (and (natp row) (<= row 256)
         (unsigned-byte-p 8 exponent)
         (if (equal row 256) (equal phase 20) (member-equal phase '(18 19)))
         (equal (fq468-projection-tile-pin 'phase-seen shell k outs) phase)
         (equal (fq468-projection-tile-pin 'row-seen shell k outs) (if (equal row 256) 0 row))
         (equal (fq468-projection-tile-pin 'exp-seen shell k outs) exponent)
         (equal (fq468-projection-tile-pin 'phase-seen dp k outs) 8)
         (equal (fq468-projection-tile-pin 'row-seen dp k outs) (if (equal row 256) 255 row))
         (equal (fq468-projection-tile-pin 'done-seen dp k outs) (if (equal row 256) 1 0))
         (equal (fq468-projection-tile-pin 'started-seen dp k outs) 1)
         (equal (fq468-projection-tile-pin 'saved-seen dp k outs) exponent)
         (equal (fq468-projection-tile-pin 'phase-seen job k outs) (if (equal row 256) 2 1))
         (equal (fq468-projection-tile-pin 'row-seen job k outs) (if (equal row 256) 0 row))
         (equal (fq468-projection-tile-pin 'exp-seen job k outs) exponent)
         (equal (fq468-projection-tile-pin 'layer-seen job k outs) 7)
         (equal (fq468-projection-tile-pin 'job-seen job k outs) 7)
         (equal (fq468-projection-tile-pin 'rows-seen job k outs) 4019)
         (equal (fq468-projection-tile-pin 'cols-seen job k outs) 256)
         (equal (fq468-projection-tile-pin 'groups-seen job k outs) 63))))

(defund fq468-g50-head-load-clock (k envs outs)
  (let ((dp (fq468-head-start-datapath-fsm-output-map)))
    (and (fq468-g50-head-shell-live-clock k envs outs)
         (fq468-g50-head-datapath-live k envs outs)
         (fq468-g50-head-job-live k envs outs)
         (equal (fq468-projection-tile-pin 'hd-seen dp k outs) 0)
         (lhprobe-constraintlist-overridemux-eval (fq468-terminal-head-activation-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))))

(local
 (defthm fq468-head-load-clock-includes-the-shell-relay-clock
   (implies (fq468-g50-head-shell-clock-environment k envs outs)
            (lhprobe-constraintlist-overridemux-eval (fq468-head-relay-shell-fsm-constraints)
                                                   (nthcdr k envs) (nthcdr k outs)))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-shell-clock-environment)
                                  (lhprobe-constraintlist-overridemux-eval))))))

(defthm fq468-g50-live-head-load-cursors-open-both-activation-ready-pins
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-relay-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (job (fq468-terminal-head-job-fsm-output-map)))
    (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                  (fq468-g50-head-load-clock k envs outs)
                  (< row 256))
             (and (equal (fq468-projection-tile-pin 'ready-seen shell k outs) 1)
                  (equal (fq468-projection-tile-pin 'ready-seen dp k outs) 0)
                  (equal (fq468-projection-tile-pin 'ready job k outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-live-head-job-load-is-ready-and-closes-start
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-head-load-relays-the-projection-ready (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-load-clock
                            fq468-g50-head-shell-live-clock fq468-g50-head-datapath-live
                            fq468-g50-head-job-live fq468-g50-head-shell-clock-environment
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-start-initializes-all-three-load-cursors
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-start-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen shell k outs)))
    (implies (and (fq468-g50-head-shell-live-clock k envs outs)
                  (fq468-g50-head-offer-environment k envs outs)
                  (fq468-g50-head-start-route-open k envs outs)
                  (fq468-g50-head-datapath-live k envs outs)
                  (fq468-g50-head-datapath-can-start k outs)
                  (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 16)
                  (unsigned-byte-p 8 exponent)
                  (fq468-g50-head-child-starts-live (+ 2 k) envs outs)
                  (equal (fq468-projection-tile-pin 'hd-seen dp (+ 2 k) outs) 0))
             (fq468-g50-head-load-cursors 0 18 exponent (+ 4 k) outs)))
  :hints (("Goal"
           :use fq468-g50-retained-final-rms-exponent-reaches-the-empty-head-load
           :in-theory (e/d (fq468-g50-head-load-cursors)
                           (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                            fq468-g50-head-shell-live-clock fq468-g50-head-offer-environment
                            fq468-g50-head-start-route-open fq468-g50-head-datapath-live
                            fq468-g50-head-datapath-can-start fq468-g50-head-child-starts-live
                            unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-load-word (k outs)
  (fq468-projection-tile-pin 'word-seen (fq468-head-relay-shell-fsm-output-map) k outs))

(local
 (defthm fq468-live-load-shell-issues-its-indexed-word
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-head-relay-shell-fsm-output-map))
          (act (fq468-terminal-head-activation-fsm-output-map))
          (word (fq468-g50-head-load-word k outs))
          (send (equal phase 19))
          (last (equal row 255))
          (next (+ 2 k)))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (< row 256)
                   (implies send (and (unsigned-byte-p 16 word) (not (equal word 32768)))))
              (and (equal (fq468-projection-tile-pin 'head-valid act k outs) (if send 1 0))
                   (implies send
                            (and (equal (fq468-projection-tile-pin 'head-row act k outs) row)
                                 (equal (fq468-projection-tile-pin 'head-word act k outs) word)
                                 (equal (fq468-projection-tile-pin 'head-last act k outs) (if last 1 0))))
                   (equal (fq468-projection-tile-pin 'phase-seen shell next outs)
                          (cond ((not send) 19) (last 20) (t 18)))
                   (equal (fq468-projection-tile-pin 'row-seen shell next outs)
                          (cond ((not send) row) (last 0) (t (+ 1 row))))
                   (equal (fq468-projection-tile-pin 'exponent-seen shell next outs) exponent))))
   :hints (("Goal"
            :cases ((equal phase 18))
            :use (fq468-g50-live-head-load-cursors-open-both-activation-ready-pins
                  (:instance fq468-g50-head-relay-shell-read-opens-the-send-state
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-g50-head-relay-shell-presents-and-retires-the-indexed-word
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-load-clock
                             fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment
                             fq468-g50-head-load-word fq468-projection-tile-pin
                             unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-load-issues-one-projection-write-only-in-send
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (dp (fq468-head-start-datapath-fsm-output-map))
          (job (fq468-terminal-head-job-fsm-output-map))
          (word (fq468-g50-head-load-word k outs))
          (send (equal phase 19)))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (< row 256)
                   (implies send (and (unsigned-byte-p 16 word) (not (equal word 32768)))))
              (and (equal (fq468-projection-tile-pin 'take-seen dp k outs) (if send 1 0))
                   (equal (fq468-projection-tile-pin 'valid-seen job k outs) (if send 1 0))
                   (equal (fq468-projection-tile-pin 'write job k outs) (if send 1 0))
                   (implies send
                            (and (equal (fq468-projection-tile-pin 'word-seen job k outs) word)
                                 (equal (fq468-projection-tile-pin 'tail-seen job k outs)
                                        (if (equal row 255) 1 0)))))))
   :hints (("Goal"
            :cases ((equal phase 18))
            :use (fq468-live-load-shell-issues-its-indexed-word
                  fq468-g50-live-head-load-cursors-open-both-activation-ready-pins
                  (:instance fq468-g50-head-load-without-a-valid-offer-cannot-transfer (base-cycle k))
                  (:instance fq468-g50-terminal-head-load-writes-the-same-qualified-activation (base-cycle k)))
            :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-load-clock
                             fq468-g50-head-datapath-live fq468-g50-head-shell-clock-environment
                             fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-load-datapath-retires-its-handshake
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (dp (fq468-head-start-datapath-fsm-output-map))
          (job (fq468-terminal-head-job-fsm-output-map))
          (word (fq468-g50-head-load-word k outs))
          (send (equal phase 19))
          (last (equal row 255))
          (next (+ 2 k)))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (< row 256)
                   (implies send (and (unsigned-byte-p 16 word) (not (equal word 32768)))))
              (and (equal (fq468-projection-tile-pin 'start-seen job k outs) 0)
                   (equal (fq468-projection-tile-pin 'phase-seen dp next outs) 8)
                   (equal (fq468-projection-tile-pin 'row-seen dp next outs)
                          (if (and send (not last)) (+ 1 row) row))
                   (equal (fq468-projection-tile-pin 'done-seen dp next outs) (if (and send last) 1 0))
                   (equal (fq468-projection-tile-pin 'started-seen dp next outs) 1)
                   (equal (fq468-projection-tile-pin 'saved-seen dp next outs) exponent))))
   :hints (("Goal"
            :use (fq468-live-load-issues-one-projection-write-only-in-send
                  fq468-g50-live-head-load-cursors-open-both-activation-ready-pins
                  (:instance fq468-g50-datapath-head-load-retains-the-exponent-and-advances-on-transfer
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-load-clock
                             fq468-g50-head-datapath-live fq468-g50-head-shell-clock-environment
                             fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-projection-load-without-an-offer-keeps-its-row
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (job (fq468-terminal-head-job-fsm-output-map)))
     (implies (and (fq468-g50-head-job-live k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen job k outs) 1)
                   (equal (fq468-projection-tile-pin 'row-seen job k outs) row)
                   (unsigned-byte-p 10 row)
                   (equal (fq468-projection-tile-pin 'start-seen job k outs) 0)
                   (equal (fq468-projection-tile-pin 'valid-seen job k outs) 0))
              (and (equal (fq468-projection-tile-pin 'phase-seen job (+ 2 k) outs) 1)
                   (equal (fq468-projection-tile-pin 'row-seen job (+ 2 k) outs) row))))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-load-without-an-activation-holds-its-index
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-job-live fq468-g50-head-shell-clock-environment
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-projection-load-with-an-eligible-offer-retires-its-row
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (job (fq468-terminal-head-job-fsm-output-map))
          (word (fq468-projection-tile-pin 'word-seen job k outs))
          (last (equal row 255)))
     (implies (and (fq468-g50-head-job-live k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen job k outs) 1)
                   (equal (fq468-projection-tile-pin 'row-seen job k outs) row)
                   (equal (fq468-projection-tile-pin 'cols-seen job k outs) 256)
                   (unsigned-byte-p 8 row)
                   (equal (fq468-projection-tile-pin 'start-seen job k outs) 0)
                   (equal (fq468-projection-tile-pin 'valid-seen job k outs) 1)
                   (equal (fq468-projection-tile-pin 'tail-seen job k outs) (if last 1 0))
                   (unsigned-byte-p 16 word) (not (equal word 32768)))
              (and (equal (fq468-projection-tile-pin 'phase-seen job (+ 2 k) outs) (if last 2 1))
                   (equal (fq468-projection-tile-pin 'row-seen job (+ 2 k) outs) (if last 0 (+ 1 row))))))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-projection-load-retires-the-indexed-activation
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-job-live fq468-g50-head-shell-clock-environment
                             fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-projection-load-preserves-the-started-job
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (job (fq468-terminal-head-job-fsm-output-map))
          (next (+ 2 k)))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-job-live k envs outs)
                   (< row 256))
              (and (equal (fq468-projection-tile-pin 'exp-seen job next outs) exponent)
                   (equal (fq468-projection-tile-pin 'layer-seen job next outs) 7)
                   (equal (fq468-projection-tile-pin 'job-seen job next outs) 7)
                   (equal (fq468-projection-tile-pin 'rows-seen job next outs) 4019)
                   (equal (fq468-projection-tile-pin 'cols-seen job next outs) 256)
                   (equal (fq468-projection-tile-pin 'groups-seen job next outs) 63))))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-projection-retains-the-latched-descriptor-outside-idle
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-job-live
                             fq468-g50-head-shell-clock-environment fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-load-job-retires-its-handshake
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (job (fq468-terminal-head-job-fsm-output-map))
          (word (fq468-g50-head-load-word k outs))
          (send (equal phase 19))
          (last (equal row 255))
          (next (+ 2 k)))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (< row 256)
                   (implies send (and (unsigned-byte-p 16 word) (not (equal word 32768)))))
              (and (equal (fq468-projection-tile-pin 'phase-seen job next outs) (if (and send last) 2 1))
                   (equal (fq468-projection-tile-pin 'row-seen job next outs)
                          (cond ((not send) row) (last 0) (t (+ 1 row))))
                   (equal (fq468-projection-tile-pin 'exp-seen job next outs) exponent)
                   (equal (fq468-projection-tile-pin 'layer-seen job next outs) 7)
                   (equal (fq468-projection-tile-pin 'job-seen job next outs) 7)
                   (equal (fq468-projection-tile-pin 'rows-seen job next outs) 4019)
                   (equal (fq468-projection-tile-pin 'cols-seen job next outs) 256)
                   (equal (fq468-projection-tile-pin 'groups-seen job next outs) 63))))
   :hints (("Goal"
            :use (fq468-live-load-issues-one-projection-write-only-in-send
                  fq468-live-load-datapath-retires-its-handshake
                  fq468-live-projection-load-preserves-the-started-job
                  fq468-live-projection-load-without-an-offer-keeps-its-row
                  fq468-live-projection-load-with-an-eligible-offer-retires-its-row)
            :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-load-clock
                             unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                             fq468-g50-head-job-live fq468-g50-head-datapath-live
                             fq468-g50-head-shell-live-clock
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-load-cursors-advance-together-only-on-the-physical-write
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (job (fq468-terminal-head-job-fsm-output-map))
         (word (fq468-g50-head-load-word k outs))
         (send (equal phase 19))
         (next-row (if send (+ 1 row) row))
         (next-phase (cond ((not send) 19) ((equal row 255) 20) (t 18))))
    (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                  (fq468-g50-head-load-clock k envs outs)
                  (< row 256)
                  (implies send (and (unsigned-byte-p 16 word) (not (equal word 32768)))))
             (and (equal (fq468-projection-tile-pin 'write job k outs) (if send 1 0))
                  (fq468-g50-head-load-cursors next-row next-phase exponent (+ 2 k) outs))))
  :hints (("Goal"
           :use (fq468-live-load-shell-issues-its-indexed-word
                 fq468-live-load-issues-one-projection-write-only-in-send
                 fq468-live-load-datapath-retires-its-handshake
                 fq468-live-load-job-retires-its-handshake)
           :in-theory (e/d (fq468-g50-head-load-cursors fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth
                            fq468-g50-head-load-clock fq468-g50-head-load-word unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
