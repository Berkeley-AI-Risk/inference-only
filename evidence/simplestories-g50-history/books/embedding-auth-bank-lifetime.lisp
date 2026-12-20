(in-package "SV")

(include-book "embedding-auth-bank-allocation-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-bank-fill-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; On a successful epoch, loading ends on its last raw return. Once padding
; or hashing starts, the bank can reach READY only through COMPARE.
(defund fq468-bank-lifetime-control-step (phase-map k outs)
  (let ((phase (fq468-auth-bank-pin phase-map 'phase-seen k outs))
        (next (fq468-auth-bank-pin phase-map 'phase-seen (+ 2 k) outs)))
    (and (posp phase) (<= phase 9)
         (if (equal phase 1)
             (and (or (equal next 1) (equal next 2) (equal next 3))
                  (implies (not (equal next 1))
                           (equal (fq468-ddr-fill-pin 'received-seen (+ 2 k) outs)
                                  (fq468-ddr-fill-pin 'size-seen (+ 2 k) outs))))
           (and (integerp next) (<= 2 next) (<= next 9)
                (equal (equal next 9) (or (equal phase 8) (equal phase 9))))))))

(defun fq468-bank-phase-history (n phase-map k outs)
  (if (zp n)
      t
    (and (fq468-bank-lifetime-control-step phase-map k outs)
         (fq468-bank-phase-history (1- n) phase-map (+ 2 k) outs))))

(defun fq468-bank-fill-prefix-length (n phase-map k outs)
  (if (or (zp n) (not (equal (fq468-auth-bank-pin phase-map 'phase-seen k outs) 1)))
      0
    (+ 1 (fq468-bank-fill-prefix-length (1- n) phase-map (+ 2 k) outs))))

(defun fq468-bank-first-ready-offset (n phase-map k outs)
  (if (or (zp n) (equal (fq468-auth-bank-pin phase-map 'phase-seen k outs) 9))
      0
    (+ 1 (fq468-bank-first-ready-offset (1- n) phase-map (+ 2 k) outs))))

(defun fq468-bank-lifetime-window (n bank phase-map route route-constraints state-map state-constraints
                                    write-map write-constraints port-constraints post-map post-constraints k envs outs)
  (if (zp n)
      t
    (and (if (equal (fq468-auth-bank-pin phase-map 'phase-seen k outs) 1)
             (fq468-bank-whole-fill-window 1 bank route route-constraints state-map state-constraints
                                           write-map write-constraints port-constraints k envs outs)
           (fq468-bank-post-fill-clock post-map post-constraints write-map write-constraints k envs outs))
         (fq468-bank-lifetime-window (1- n) bank phase-map route route-constraints state-map state-constraints
                                     write-map write-constraints port-constraints post-map post-constraints (+ 2 k) envs outs))))

(local (defthm fq468-bank-after-clock-adds-a-suffix
  (implies (and (natp first) (natp later))
           (equal (fq468-after-clocks (+ first later) k)
                  (fq468-after-clocks later (fq468-after-clocks first k))))
  :hints (("Goal" :induct (fq468-after-clocks first k) :in-theory (enable fq468-after-clocks)))
  :rule-classes nil))

(local (defthm fq468-bank-after-one-clock-is-the-next-sample
  (equal (fq468-after-clocks 1 k) (+ 2 k))
  :hints (("Goal" :expand ((fq468-after-clocks 1 k) (fq468-after-clocks 0 (+ 2 k)))))))

(local (defthm fq468-bank-lifetime-after-fill-is-a-post-fill-window
  (implies (and (not (equal (fq468-auth-bank-pin phase-map 'phase-seen k outs) 1))
                (fq468-bank-phase-history n phase-map k outs)
                (fq468-bank-lifetime-window n bank phase-map route route-constraints state-map state-constraints
                                            write-map write-constraints port-constraints post-map post-constraints k envs outs))
           (fq468-bank-post-fill-window n post-map post-constraints write-map write-constraints k envs outs))
  :hints (("Goal"
           :induct (fq468-bank-phase-history n phase-map k outs)
           :in-theory (e/d (fq468-bank-phase-history fq468-bank-lifetime-window fq468-bank-post-fill-window
                            fq468-bank-lifetime-control-step)
                           (fq468-auth-bank-pin fq468-ddr-fill-pin fq468-bank-whole-fill-window fq468-bank-post-fill-clock))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defthm fq468-bank-lifetime-separates-the-fill-from-the-post-fill-hold
  (let* ((fill-clocks (fq468-bank-fill-prefix-length n phase-map k outs))
         (sealed (fq468-after-clocks fill-clocks k))
         (end (fq468-after-clocks n k))
         (post (- n fill-clocks)))
    (implies (and (natp n)
                  (fq468-bank-phase-history n phase-map k outs)
                  (fq468-bank-lifetime-window n bank phase-map route route-constraints state-map state-constraints
                                              write-map write-constraints port-constraints post-map post-constraints k envs outs)
                  (equal (fq468-auth-bank-pin phase-map 'phase-seen end outs) 9))
             (and (natp fill-clocks) (<= fill-clocks n)
                  (fq468-bank-whole-fill-window fill-clocks bank route route-constraints state-map state-constraints
                                                write-map write-constraints port-constraints k envs outs)
                  (fq468-bank-post-fill-window post post-map post-constraints write-map write-constraints sealed envs outs)
                  (equal (fq468-after-clocks post sealed) end)
                  (implies (equal (fq468-auth-bank-pin phase-map 'phase-seen k outs) 1)
                           (and (posp fill-clocks) (< fill-clocks n)
                                (or (equal (fq468-auth-bank-pin phase-map 'phase-seen sealed outs) 2)
                                    (equal (fq468-auth-bank-pin phase-map 'phase-seen sealed outs) 3))
                                (equal (fq468-ddr-fill-pin 'received-seen sealed outs)
                                       (fq468-ddr-fill-pin 'size-seen sealed outs)))))))
  :hints (("Goal"
           :induct (fq468-bank-phase-history n phase-map k outs)
           :in-theory (e/d (fq468-bank-phase-history fq468-bank-lifetime-window fq468-bank-lifetime-control-step
                            fq468-bank-fill-prefix-length fq468-after-clocks fq468-bank-whole-fill-window)
                           (fq468-auth-bank-pin fq468-ddr-fill-pin fq468-bank-post-fill-window
                            fq468-bank-loaded-fill-clock fq468-bank-post-fill-clock fq468-clock fq468-bank-write-samples-agree))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-bank-lifetime-after-fill-is-a-post-fill-window
                 (:instance fq468-bank-lifetime-after-fill-is-a-post-fill-window (n (1- n)) (k (+ 2 k))))
           :do-not-induct t)
          ("Subgoal *1/1" :in-theory (enable fq468-bank-post-fill-window)))
  :rule-classes nil)

(defthm fq468-bank-phase-history-identifies-the-first-verified-clock
  (let* ((ready (fq468-bank-first-ready-offset n phase-map k outs))
         (ready-clock (fq468-after-clocks ready k)))
    (implies (and (natp n)
                  (fq468-bank-phase-history n phase-map k outs)
                  (equal (fq468-auth-bank-pin phase-map 'phase-seen (fq468-after-clocks n k) outs) 9))
             (and (natp ready) (<= ready n)
                  (equal (fq468-auth-bank-pin phase-map 'phase-seen ready-clock outs) 9)
                  (implies (posp ready)
                           (equal (fq468-auth-bank-pin phase-map 'phase-seen (fq468-after-clocks (1- ready) k) outs) 8)))))
  :hints (("Goal"
           :induct (fq468-bank-phase-history n phase-map k outs)
           :in-theory (e/d (fq468-bank-phase-history fq468-bank-lifetime-control-step fq468-bank-first-ready-offset fq468-after-clocks)
                           (fq468-auth-bank-pin fq468-ddr-fill-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-bank-allocation-offset-measures-the-remaining-lifetime
  (implies (and (natp epoch-clocks) (natp allocation-offset) (< allocation-offset epoch-clocks))
           (equal (fq468-after-clocks (- (- epoch-clocks allocation-offset) 1)
                                     (+ 2 (fq468-after-clocks allocation-offset epoch-start)))
                  (fq468-after-clocks epoch-clocks epoch-start)))
  :hints (("Goal"
           :use ((:instance fq468-bank-after-clock-adds-a-suffix
                   (first (+ 1 allocation-offset)) (later (- (- epoch-clocks allocation-offset) 1)) (k epoch-start))
                 (:instance fq468-bank-after-clock-adds-a-suffix (first allocation-offset) (later 1) (k epoch-start)))
           :in-theory (disable fq468-after-clocks)
           :expand ((fq468-after-clocks 1 (fq468-after-clocks allocation-offset epoch-start))
                    (fq468-after-clocks 0 (+ 2 (fq468-after-clocks allocation-offset epoch-start))))
           :do-not-induct t))
  :rule-classes nil)
