(in-package "SV")

(include-book "kv-ddr-request-fifo-destination" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-kv-ddr-request-slot-hold-window (n watch k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-ddr-request-source-clock k envs outs)
         (not (fq468-kv-ddr-request-source-hit watch k envs outs))
         (fq468-kv-ddr-request-slot-hold-window (1- n) watch (+ 2 k) envs outs))))

(defthm fq468-g50-kv-request-fifo-retains-a-written-slot-until-another-write-to-it
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n)
                  (natp k)
                  (unsigned-byte-p 2 watch)
                  (integerp (fq468-kv-ddr-request-source-cell watch k outs))
                  (fq468-kv-ddr-request-slot-hold-window n watch k envs outs))
             (equal (fq468-kv-ddr-request-source-cell watch (+ k (* 2 n)) outs)
                    (fq468-kv-ddr-request-source-cell watch k outs))))
  :hints (("Goal"
           :induct (fq468-kv-ddr-request-slot-hold-window n watch k envs (fq468-outputs envs initst))
           :in-theory
           (disable fq468-outputs fq468-kv-ddr-request-source-cell fq468-kv-ddr-request-source-clock
                    fq468-kv-ddr-request-source-hit fq468-kv-ddr-request-source-pin unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-request-source-clock-installs-or-holds-the-watched-packet
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-request-destination-advance (k envs outs)
  (and (equal (fq468-kv-ddr-request-app-edge k envs) 1)
       (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
       (equal (fq468-kv-ddr-request-destination-pin 'ready-seen k outs) 1)))

(defun fq468-kv-ddr-request-read-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-ddr-request-destination-clock k envs outs)
         (not (fq468-kv-ddr-request-destination-advance k envs outs))
         (fq468-kv-ddr-request-read-hold-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-kv-request-read-pointer-is-unchanged-before-the-first-app-pop
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k) (fq468-kv-ddr-request-read-hold-window n k envs outs))
             (and (equal (fq468-kv-ddr-request-destination-pin 'pointer-seen (+ k (* 2 n)) outs)
                         (fq468-kv-ddr-request-destination-pin 'pointer-seen k outs))
                  (equal (fq468-kv-ddr-request-destination-pin 'gray-seen (+ k (* 2 n)) outs)
                         (fq468-kv-ddr-request-destination-pin 'gray-seen k outs)))))
  :hints (("Goal"
           :induct (fq468-kv-ddr-request-read-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-ddr-request-destination-pin
                               fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-destination-advance)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-request-destination-clock-updates-the-physical-control
           :in-theory (enable fq468-kv-ddr-request-destination-advance)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-kv-ddr-request-fifo-source-and-destination-observe-the-same-memory
  (equal (fq468-kv-ddr-request-prefetch-pin 'memory-seen k outs)
         (fq468-kv-ddr-request-source-pin 'memory-seen k outs))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-kv-ddr-request-prefetch-pin fq468-kv-ddr-request-source-pin
                 fq468-projection-tile-pin fq468-kv-ddr-request-fifo-destination-ports-fsm-output-map
                 fq468-kv-ddr-request-fifo-source-ports-fsm-output-map)
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))))

(local (defthm fq468-kv-ddr-request-fifo-slot-is-indexed-by-the-two-low-address-bits
  (equal (fq468-kv-ddr-request-slot (loghead 2 pointer) memory)
         (fq468-kv-ddr-request-slot pointer memory))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-request-slot)))))

(defthm fq468-g50-kv-request-fifo-captures-the-packet-at-the-original-source-clock
  (let* ((outs (fq468-outputs envs initst))
         (pointer (fq468-kv-ddr-request-source-pin 'pointer-seen k outs))
         (watch (loghead 2 pointer))
         (installed (+ 2 k))
         (prefetch (+ installed (* 2 stalls)))
         (offered (+ 2 prefetch))
         (packet (fq468-kv-ddr-request-source-pin 'packet-seen k outs)))
    (implies (and (natp k) (natp stalls)
                  (fq468-kv-ddr-request-source-clock k envs outs)
                  (fq468-kv-ddr-request-source-hit watch k envs outs)
                  (equal (fq468-kv-ddr-request-destination-pin 'pointer-seen k outs) pointer)
                  (fq468-kv-ddr-request-slot-hold-window stalls watch installed envs outs)
                  (fq468-kv-ddr-request-read-hold-window (+ 1 stalls) k envs outs)
                  (fq468-kv-ddr-request-prefetch-clock prefetch envs outs))
             (and (equal (fq468-kv-ddr-request-destination-pin 'valid-seen offered outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen offered outs) packet))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-request-source-clock-installs-or-holds-the-watched-packet
                   (watch (loghead 2 (fq468-kv-ddr-request-source-pin 'pointer-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-kv-request-fifo-retains-a-written-slot-until-another-write-to-it
                   (n stalls) (k (+ 2 k))
                   (watch (loghead 2 (fq468-kv-ddr-request-source-pin 'pointer-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-kv-request-read-pointer-is-unchanged-before-the-first-app-pop
                   (n (+ 1 stalls)))
                 (:instance fq468-g50-kv-request-destination-prefetch-registers-the-addressed-physical-packet
                   (k (+ 2 k (* 2 stalls)))))
           :in-theory
           (e/d (fq468-kv-ddr-request-source-cell bitops::unsigned-byte-p-of-loghead)
                (fq468-outputs fq468-kv-ddr-request-source-clock fq468-kv-ddr-request-source-pin
                 fq468-kv-ddr-request-source-hit fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-prefetch-pin fq468-kv-ddr-request-prefetch-clock
                 fq468-kv-ddr-request-slot-hold-window fq468-kv-ddr-request-read-hold-window
                 fq468-kv-ddr-request-slot loghead unsigned-byte-p))
           :do-not-induct t)
          (and stable-under-simplificationp
               '(:in-theory (enable fq468-kv-ddr-request-source-clock))))
  :rule-classes nil)
