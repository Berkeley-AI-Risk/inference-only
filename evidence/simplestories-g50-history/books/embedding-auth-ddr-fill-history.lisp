(in-package "SV")

(include-book "embedding-auth-ddr-fill-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-ddr-fill-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-ddr-fill-control-fsm-output-map))) (nth k outs)))

(defund fq468-ddr-transfer-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-auth-ddr-edge-fsm-output-map))) (nth k outs)))

(defund fq468-ddr-fill-clock (k envs outs)
  (let ((page (fq468-ddr-fill-pin 'page-seen k outs))
        (size (fq468-ddr-fill-pin 'size-seen k outs))
        (issued (fq468-ddr-fill-pin 'issued-seen k outs))
        (received (fq468-ddr-fill-pin 'received-seen k outs)))
    (and (fq468-clock (fq468-auth-ddr-edge-fsm-constraints) k envs outs)
         (fq468-clock (fq468-auth-ddr-fill-control-fsm-constraints) k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (equal (fq468-ddr-fill-pin 'lock-seen k outs) 1)
         (equal (fq468-ddr-fill-pin 'phase-seen k outs) 4)
         (equal (fq468-ddr-fill-pin 'fault-seen k outs) 0)
         (equal (fq468-ddr-fill-pin 'rise-fault-seen (+ 1 k) outs) 0)
         (equal (fq468-ddr-fill-pin 'protocol-seen k outs) 0)
         (equal (fq468-ddr-fill-pin 'rise-protocol-seen (+ 1 k) outs) 0)
         (equal (fq468-ddr-fill-pin 'rise-issue-seen (+ 1 k) outs) (fq468-ddr-fill-pin 'issue-seen k outs))
         (equal (fq468-ddr-fill-pin 'rise-receive-seen (+ 1 k) outs) (fq468-ddr-fill-pin 'receive-seen k outs))
         (unsigned-byte-p 11 page) (< page 1774)
         (unsigned-byte-p 8 size) (equal size (if (equal page 1773) 118 128))
         (unsigned-byte-p 8 issued) (unsigned-byte-p 8 received) (<= received issued) (<= issued size)
         (unsigned-byte-p 4 (fq468-ddr-transfer-pin 'bank-ready-seen k outs))
         (unsigned-byte-p 1 (fq468-ddr-transfer-pin 'ready-seen k outs))
         (unsigned-byte-p 1 (fq468-ddr-transfer-pin 'valid-seen k outs))
         (unsigned-byte-p 1 (fq468-ddr-transfer-pin 'error-seen k outs)))))

(local (defthm fq468-ddr-history-phase-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-ddr-first-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-ddr-current-and-next-counter-probes-agree
  (and (equal (fq468-ddr-fill-pin 'next-page k outs) (fq468-ddr-fill-pin 'page-seen k outs))
       (equal (fq468-ddr-fill-pin 'next-size k outs) (fq468-ddr-fill-pin 'size-seen k outs))
       (equal (fq468-ddr-fill-pin 'next-issued k outs) (fq468-ddr-fill-pin 'issued-seen k outs))
       (equal (fq468-ddr-fill-pin 'next-received k outs) (fq468-ddr-fill-pin 'received-seen k outs)))
  :hints (("Goal" :in-theory (enable fq468-ddr-fill-pin fq468-auth-ddr-fill-control-fsm-output-map)))))

(defthm fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns
  (let* ((outs (fq468-outputs envs initst))
         (page (fq468-ddr-fill-pin 'page-seen k outs))
         (size (fq468-ddr-fill-pin 'size-seen k outs))
         (issued (fq468-ddr-fill-pin 'issued-seen k outs))
         (received (fq468-ddr-fill-pin 'received-seen k outs))
         (issue (fq468-ddr-fill-pin 'issue-seen k outs))
         (receive (fq468-ddr-fill-pin 'receive-seen k outs)))
    (implies (fq468-ddr-fill-clock k envs outs)
             (and (natp issued) (natp received)
                  (unsigned-byte-p 1 issue) (unsigned-byte-p 1 receive)
                  (implies (equal issue 1)
                    (and (< issued size)
                         (equal (fq468-ddr-transfer-pin 'address k outs) (+ (* 128 page) issued))))
                  (implies (equal receive 1) (< received issued))
                  (equal (fq468-ddr-fill-pin 'issued-seen (+ 2 k) outs) (+ issued issue))
                  (equal (fq468-ddr-fill-pin 'received-seen (+ 2 k) outs) (+ received receive))
                  (equal (fq468-ddr-fill-pin 'page-seen (+ 2 k) outs) page)
                  (equal (fq468-ddr-fill-pin 'size-seen (+ 2 k) outs) size))))
  :hints (("Goal"
           :use (fq468-ddr-history-phase-indices
                 (:instance fq468-ddr-first-sample-has-no-overrides (samples (nthcdr k envs)))
                 (:instance fq468-g50-ddr-fill-issues-in-page-order-and-selects-its-bank (base-cycle k))
                 (:instance fq468-g50-ddr-fill-counters-advance-on-actual-transfers
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-ddr-fill-clock fq468-ddr-fill-pin fq468-ddr-transfer-pin fq468-clock fq468-outputs
                            fq468-auth-ddr-fill-control-fsm-output-map fq468-auth-ddr-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            acl2::take-of-1 svex-envlists-ovtestsimilar-is-an-equivalence
                            lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval loghead logbitp floor oddp))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-ddr-fill-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-ddr-fill-clock k envs outs)
         (fq468-ddr-fill-window (1- n) (+ 2 k) envs outs))))

(defun fq468-ddr-accepted-addresses (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-ddr-accepted-addresses (1- n) (+ 2 k) outs)))
      (if (equal (fq468-ddr-fill-pin 'issue-seen k outs) 1)
          (cons (fq468-ddr-transfer-pin 'address k outs) rest)
        rest))))

(defun fq468-ddr-contiguous-addresses (count first)
  (if (zp count)
      nil
    (cons first (fq468-ddr-contiguous-addresses (1- count) (1+ first)))))

(local (defthm fq468-ddr-empty-address-prefix
  (equal (fq468-ddr-contiguous-addresses 0 first) nil)
  :hints (("Goal" :in-theory (enable fq468-ddr-contiguous-addresses)))))

(defthm fq468-g50-ddr-accepted-fill-addresses-are-contiguous-in-issue-order
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (page (fq468-ddr-fill-pin 'page-seen k outs))
         (initial (fq468-ddr-fill-pin 'issued-seen k outs))
         (final (fq468-ddr-fill-pin 'issued-seen end outs)))
    (implies (and (fq468-ddr-fill-window n k envs outs) (natp initial))
             (and (natp final) (<= initial final)
                  (equal (fq468-ddr-fill-pin 'page-seen end outs) page)
                  (equal (fq468-ddr-accepted-addresses n k outs)
                         (fq468-ddr-contiguous-addresses (- final initial) (+ (* 128 page) initial))))))
  :hints (("Goal" :induct (fq468-ddr-fill-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-ddr-fill-window fq468-after-clocks fq468-ddr-accepted-addresses)
                           (fq468-outputs fq468-ddr-fill-pin fq468-ddr-transfer-pin fq468-ddr-fill-clock
                            fq468-ddr-contiguous-addresses))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns
           :in-theory (e/d (fq468-ddr-fill-window fq468-after-clocks fq468-ddr-accepted-addresses)
                           (fq468-outputs fq468-ddr-fill-pin fq468-ddr-transfer-pin fq468-ddr-fill-clock))
           :do-not-induct t))
  :rule-classes nil)
