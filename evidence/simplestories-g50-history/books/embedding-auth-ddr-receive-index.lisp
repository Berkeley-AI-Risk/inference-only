(in-package "SV")

(include-book "embedding-auth-ddr-fill-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-ddr-allocation-clock (k envs outs)
  (let ((page (fq468-ddr-fill-pin 'page-seen k outs))
        (ready (fq468-ddr-fill-pin 'begin-ready-seen k outs)))
    (and (fq468-clock (fq468-auth-ddr-fill-control-fsm-constraints) k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (equal (fq468-ddr-fill-pin 'lock-seen k outs) 1)
         (equal (fq468-ddr-fill-pin 'phase-seen k outs) 3)
         (equal (fq468-ddr-fill-pin 'fault-seen k outs) 0)
         (equal (fq468-ddr-fill-pin 'rise-fault-seen (+ 1 k) outs) 0)
         (equal (fq468-ddr-fill-pin 'protocol-seen k outs) 0)
         (equal (fq468-ddr-fill-pin 'rise-protocol-seen (+ 1 k) outs) 0)
         (equal (fq468-ddr-fill-pin 'rise-begin-ready-seen (+ 1 k) outs) ready)
         (unsigned-byte-p 11 page)
         (unsigned-byte-p 8 (fq468-ddr-fill-pin 'size-seen k outs))
         (unsigned-byte-p 4 ready)
         (logbitp (loghead 2 page) ready))))

(local (defthm fq468-ddr-index-allocation-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-ddr-allocation-retains-the-page-and-clears-the-counters
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-ddr-allocation-clock k envs outs)
             (and (equal (fq468-ddr-fill-pin 'issued-seen (+ 2 k) outs) 0)
                  (equal (fq468-ddr-fill-pin 'received-seen (+ 2 k) outs) 0)
                  (equal (fq468-ddr-fill-pin 'page-seen (+ 2 k) outs)
                         (fq468-ddr-fill-pin 'page-seen k outs))
                  (equal (fq468-ddr-fill-pin 'size-seen (+ 2 k) outs)
                         (fq468-ddr-fill-pin 'size-seen k outs)))))
  :hints (("Goal"
           :use (fq468-ddr-index-allocation-phase-indices
                 (:instance fq468-g50-allocated-ddr-fill-starts-with-empty-counters
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-ddr-allocation-clock fq468-ddr-fill-pin fq468-outputs fq468-clock
                            fq468-auth-ddr-fill-control-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            unsigned-byte-p loghead logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-qualified-fill-does-not-issue-beyond-the-page
  (implies (fq468-ddr-fill-clock k envs outs)
           (<= (fq468-ddr-fill-pin 'issued-seen k outs) (fq468-ddr-fill-pin 'size-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-ddr-fill-clock)))
  :rule-classes nil))

(defthm fq468-g50-last-ddr-return-drains-all-issued-words-in-the-fill
  (let* ((outs (fq468-outputs envs initst))
         (size (fq468-ddr-fill-pin 'size-seen k outs))
         (received (fq468-ddr-fill-pin 'received-seen k outs)))
    (implies (and (fq468-ddr-fill-clock k envs outs)
                  (equal (fq468-ddr-fill-pin 'receive-seen k outs) 1)
                  (equal (+ 1 received) size))
             (and (equal (fq468-ddr-fill-pin 'issue-seen k outs) 0)
                  (equal (fq468-ddr-fill-pin 'issued-seen (+ 2 k) outs) size)
                  (equal (fq468-ddr-fill-pin 'received-seen (+ 2 k) outs) size))))
  :hints (("Goal"
           :use (fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns
                 (:instance fq468-qualified-fill-does-not-issue-beyond-the-page (outs (fq468-outputs envs initst))))
           :in-theory (e/d (unsigned-byte-p)
                           (fq468-ddr-fill-clock fq468-ddr-fill-pin fq468-ddr-transfer-pin fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)

(local (defun fq468-ddr-rank-induction (rank count first)
  (if (or (zp rank) (zp count))
      first
    (fq468-ddr-rank-induction (1- rank) (1- count) (1+ first)))))

(local (defthm fq468-nth-of-contiguous-ddr-addresses
  (implies (and (natp rank) (natp count) (< rank count) (integerp first))
           (equal (nth rank (fq468-ddr-contiguous-addresses count first)) (+ first rank)))
  :hints (("Goal" :induct (fq468-ddr-rank-induction rank count first)
           :in-theory (e/d (nth) (fq468-ddr-contiguous-addresses)))
          ("Subgoal *1/2" :expand ((fq468-ddr-contiguous-addresses count first)))
          ("Subgoal *1/1" :expand ((fq468-ddr-contiguous-addresses count first))))
  :rule-classes nil))

(local (defthm fq468-ddr-fill-base-address-is-an-integer
  (implies (fq468-ddr-fill-clock k envs outs)
           (integerp (* 128 (fq468-ddr-fill-pin 'page-seen k outs))))
  :hints (("Goal" :in-theory (enable fq468-ddr-fill-clock)))
  :rule-classes nil))

(defthm fq468-g50-ddr-receive-counter-selects-the-issued-address-in-this-fill
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (end (fq468-after-clocks n start))
         (page (fq468-ddr-fill-pin 'page-seen end outs))
         (received (fq468-ddr-fill-pin 'received-seen end outs)))
    (implies (and (fq468-ddr-allocation-clock k envs outs)
                  (fq468-ddr-fill-window n start envs outs)
                  (fq468-ddr-fill-clock end envs outs)
                  (equal (fq468-ddr-fill-pin 'receive-seen end outs) 1))
             (and (< received (fq468-ddr-fill-pin 'issued-seen end outs))
                  (equal (nth received (fq468-ddr-accepted-addresses n start outs))
                         (+ (* 128 page) received)))))
  :hints (("Goal"
           :use (fq468-g50-ddr-allocation-retains-the-page-and-clears-the-counters
                 (:instance fq468-g50-ddr-accepted-fill-addresses-are-contiguous-in-issue-order (k (+ 2 k)))
                 (:instance fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns
                   (k (fq468-after-clocks n (+ 2 k))))
                 (:instance fq468-ddr-fill-base-address-is-an-integer
                   (k (fq468-after-clocks n (+ 2 k))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-nth-of-contiguous-ddr-addresses
                   (first (* 128 (fq468-ddr-fill-pin 'page-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst))))
                   (count (fq468-ddr-fill-pin 'issued-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst)))
                   (rank (fq468-ddr-fill-pin 'received-seen (fq468-after-clocks n (+ 2 k)) (fq468-outputs envs initst)))))
           :in-theory (disable fq468-outputs fq468-ddr-allocation-clock fq468-ddr-fill-window fq468-ddr-fill-clock
                               fq468-ddr-fill-pin fq468-after-clocks fq468-ddr-accepted-addresses
                               fq468-ddr-contiguous-addresses nth)
           :do-not-induct t))
  :rule-classes nil)
