(in-package "SV")

(include-book "embedding-auth-request-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-auth-request-is-pending (rank address k outs)
  (and (unsigned-byte-p 6 rank)
       (< rank (fq468-auth-queue-control-pin 'req-count-seen k outs))
       (unsigned-byte-p 18 address)
       (equal (fq468-auth-request-address-at-rank rank k outs) address)))

(defun fq468-auth-request-rank-after (n k rank outs)
  (if (zp n)
      rank
    (fq468-auth-request-rank-after (1- n) (+ 2 k)
      (- rank (fq468-auth-queue-control-pin 'dispatch-seen k outs)) outs)))

(defun fq468-auth-request-survives (n k rank envs outs)
  (if (zp n)
      t
    (let ((dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs)))
      (and (fq468-auth-request-history-clock k envs outs)
           (<= dispatch rank)
           (fq468-auth-request-survives (1- n) (+ 2 k) (- rank dispatch) envs outs)))))

(local (defthm fq468-a-qualified-admission-appends-its-address-at-the-live-rank
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (address (fq468-auth-request-write-pin 'address-seen k outs)))
    (implies (and (fq468-auth-request-history-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1))
             (fq468-auth-request-is-pending (- count dispatch) (loghead 18 address) (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-request-ring-keeps-and-appends-addresses-in-admission-order (rank 0)))
           :in-theory (e/d (fq468-auth-request-is-pending fq468-auth-request-history-clock
                            fq468-auth-healthy-queue-clock fq468-service-queue-shape
                            fq468-service-queue-legal-transfer unsigned-byte-p integer-range-p
                            bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-auth-request-address-at-rank fq468-auth-queue-control-pin
                            fq468-auth-request-write-pin fq468-clock fq468-auth-request-slot-clock
                            fq468-auth-request-head-pin fq468-auth-head-valid-pin unsigned-4vec-p loghead))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-a-surviving-request-advances-toward-the-head
  (let* ((outs (fq468-outputs envs initst))
         (pop (fq468-auth-queue-control-pin 'dispatch-seen k outs)))
    (implies (and (fq468-auth-request-history-clock k envs outs)
                  (fq468-auth-request-is-pending rank address k outs)
                  (<= pop rank))
             (fq468-auth-request-is-pending (- rank pop) address (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-request-ring-keeps-and-appends-addresses-in-admission-order
                   (rank (- rank (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-auth-request-is-pending fq468-auth-request-history-clock
                            fq468-auth-healthy-queue-clock fq468-service-queue-shape
                            fq468-service-queue-legal-transfer unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-auth-request-address-at-rank fq468-auth-queue-control-pin
                            fq468-clock fq468-auth-request-slot-clock fq468-auth-request-head-pin
                            fq468-auth-head-valid-pin unsigned-4vec-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-request-survival-qualifies-head-history
  (implies (fq468-auth-request-survives n k rank envs outs)
           (fq468-auth-request-history-window n k envs outs))
  :hints (("Goal" :induct (fq468-auth-request-survives n k rank envs outs)
           :in-theory (enable fq468-auth-request-survives fq468-auth-request-history-window)))
  :rule-classes nil))

(local (defthm fq468-a-pending-request-retains-its-address-during-survival
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-auth-request-is-pending rank address k outs)
                  (fq468-auth-request-survives n k rank envs outs))
             (fq468-auth-request-is-pending (fq468-auth-request-rank-after n k rank outs) address
                                           (fq468-after-clocks n k) outs)))
  :hints (("Goal" :induct (fq468-auth-request-survives n k rank envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-auth-request-rank-after fq468-auth-request-survives fq468-after-clocks)
                           (fq468-outputs fq468-auth-queue-control-pin fq468-auth-request-is-pending
                            fq468-auth-request-history-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-a-surviving-request-advances-toward-the-head))
  :rule-classes nil))

(defthm fq468-g50-admitted-service-request-dispatches-its-original-address
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 k))
         (end (fq468-after-clocks n first))
         (rank (- (fq468-auth-queue-control-pin 'req-count-seen k outs)
                  (fq468-auth-queue-control-pin 'dispatch-seen k outs)))
         (address (fq468-auth-request-write-pin 'address-seen k outs)))
    (implies (and (fq468-auth-request-history-clock k envs outs)
                  (fq468-auth-request-head-agrees k outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                  (fq468-auth-request-survives n first rank envs outs)
                  (equal (fq468-auth-request-rank-after n first rank outs) 0)
                  (fq468-auth-request-history-clock end envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen end outs) 1))
             (equal (fq468-auth-request-head-pin 'head-seen end outs) (loghead 18 address))))
  :hints (("Goal"
           :use (fq468-a-qualified-admission-appends-its-address-at-the-live-rank
                 fq468-g50-request-head-keeps-the-oldest-pending-address
                 (:instance fq468-auth-request-survival-qualifies-head-history
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))
                   (rank (- (fq468-auth-queue-control-pin 'req-count-seen k (fq468-outputs envs initst))
                            (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-request-head-invariant-holds-through-qualified-history (k (+ 2 k)))
                 (:instance fq468-g50-request-head-keeps-the-oldest-pending-address
                   (k (fq468-after-clocks n (+ 2 k))))
                 (:instance fq468-a-pending-request-retains-its-address-during-survival
                   (k (+ 2 k))
                   (rank (- (fq468-auth-queue-control-pin 'req-count-seen k (fq468-outputs envs initst))
                            (fq468-auth-queue-control-pin 'dispatch-seen k (fq468-outputs envs initst))))
                   (address (loghead 18 (fq468-auth-request-write-pin 'address-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-auth-request-is-pending)
                           (fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin
                            fq468-auth-request-survives fq468-auth-request-rank-after fq468-auth-request-history-window
                            fq468-auth-request-history-clock fq468-auth-request-head-agrees fq468-auth-request-head-pin
                            fq468-auth-request-write-pin fq468-auth-request-address-at-rank loghead unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
