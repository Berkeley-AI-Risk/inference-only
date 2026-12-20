(in-package "SV")

(include-book "embedding-weight-accounting-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-weight-accounting-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-weight-accounting-fsm-output-map))) (nth k outs)))

(defund fq468-weight-accounting-state (base k outs)
  (let ((issued (fq468-weight-accounting-pin 'issued-seen k outs))
        (consumed (fq468-weight-accounting-pin 'consumed-seen k outs))
        (pending (fq468-weight-accounting-pin 'pending-seen k outs))
        (accepted (fq468-weight-accounting-pin 'accepted-seen k outs)))
    (and (unsigned-byte-p 18 base) (<= (+ base 640) 211800)
         (equal (fq468-weight-accounting-pin 'base-seen k outs) base)
         (equal (fq468-weight-accounting-pin 'words-seen k outs) 640)
         (equal (fq468-weight-accounting-pin 'beats-seen k outs) 256)
         (equal (fq468-weight-accounting-pin 'phase-seen k outs) 4)
         (equal (fq468-weight-accounting-pin 'owner-seen k outs) 2)
         (natp consumed) (natp issued) (<= consumed issued) (<= issued 640)
         (equal pending (- issued consumed))
         (natp accepted) (< accepted 256))))

(defund fq468-weight-accounting-clock (k envs outs)
  (let ((issue (fq468-weight-accounting-pin 'issue-seen k outs))
        (receive (fq468-weight-accounting-pin 'receive-seen k outs))
        (retire (fq468-weight-accounting-pin 'retire-seen k outs))
        (response (fq468-weight-accounting-pin 'response-seen k outs))
        (pending (fq468-weight-accounting-pin 'pending-seen k outs)))
    (and (fq468-clock (fq468-weight-accounting-fsm-constraints) k envs outs)
         (equal (fq468-weight-accounting-pin 'reset-seen k outs) 1)
         (equal (fq468-weight-accounting-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-weight-accounting-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-weight-accounting-pin 'clear-seen k outs) 0)
         (equal (fq468-weight-accounting-pin 'rise-clear-seen (+ 1 k) outs) 0)
         (equal (fq468-weight-accounting-pin 'fail-seen k outs) 0)
         (equal (fq468-weight-accounting-pin 'meta-fail-seen k outs) 0)
         (equal (fq468-weight-accounting-pin 'upstream-seen k outs) 0)
         (equal (fq468-weight-accounting-pin 'error-seen k outs) 0)
         (equal (fq468-weight-accounting-pin 'rise-error-seen (+ 1 k) outs) 0)
         (equal (fq468-weight-accounting-pin 'rise-issue-seen (+ 1 k) outs) issue)
         (equal (fq468-weight-accounting-pin 'rise-receive-seen (+ 1 k) outs) receive)
         (equal (fq468-weight-accounting-pin 'rise-retire-seen (+ 1 k) outs) retire)
         (equal (fq468-weight-accounting-pin 'rise-response-seen (+ 1 k) outs) response)
         (unsigned-byte-p 1 (fq468-weight-accounting-pin 'ready-seen k outs))
         (unsigned-byte-p 1 issue) (unsigned-byte-p 1 receive) (unsigned-byte-p 1 retire)
         (unsigned-byte-p 1 response)
         (<= receive response) (implies (equal response 1) (< 0 pending))
         (< (+ (fq468-weight-accounting-pin 'accepted-seen k outs) retire) 256))))

(local (defthm fq468-weight-accounting-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-weight-accounting-preserves-the-group-and-advances-the-counters
  (let* ((outs (fq468-outputs envs initst))
         (issue (fq468-weight-accounting-pin 'issue-seen k outs))
         (receive (fq468-weight-accounting-pin 'receive-seen k outs))
         (retire (fq468-weight-accounting-pin 'retire-seen k outs))
         (issued (fq468-weight-accounting-pin 'issued-seen k outs))
         (consumed (fq468-weight-accounting-pin 'consumed-seen k outs))
         (accepted (fq468-weight-accounting-pin 'accepted-seen k outs)))
    (implies (and (fq468-weight-accounting-state base k outs)
                  (fq468-weight-accounting-clock k envs outs))
             (and (fq468-weight-accounting-state base (+ 2 k) outs)
                  (equal (fq468-weight-accounting-pin 'issued-seen (+ 2 k) outs) (+ issued issue))
                  (equal (fq468-weight-accounting-pin 'consumed-seen (+ 2 k) outs) (+ consumed receive))
                  (equal (fq468-weight-accounting-pin 'accepted-seen (+ 2 k) outs) (+ accepted retire))
                  (implies (equal issue 1)
                           (equal (fq468-weight-accounting-pin 'address k outs) (+ base issued))))))
  :hints (("Goal"
           :use (fq468-weight-accounting-indices
                 (:instance fq468-g50-tied-weight-request-accepts-exactly-the-next-group-address (base-cycle k))
                 (:instance fq468-g50-live-weight-clock-counts-the-actual-transfers
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-weight-accounting-state fq468-weight-accounting-clock
                            fq468-weight-accounting-pin fq468-weight-accounting-fsm-output-map
                            fq468-outputs fq468-clock unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-weight-live-strobes-are-binary
  (implies (fq468-weight-accounting-clock k envs outs)
           (and
                (or (equal (fq468-weight-accounting-pin 'issue-seen k outs) 0)
                    (equal (fq468-weight-accounting-pin 'issue-seen k outs) 1))
                (or (equal (fq468-weight-accounting-pin 'receive-seen k outs) 0)
                    (equal (fq468-weight-accounting-pin 'receive-seen k outs) 1))
                (or (equal (fq468-weight-accounting-pin 'retire-seen k outs) 0)
                    (equal (fq468-weight-accounting-pin 'retire-seen k outs) 1))))
  :hints (("Goal"
           :in-theory (enable fq468-weight-accounting-clock unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-weight-state-counters-are-natural
  (implies (fq468-weight-accounting-state base k outs)
           (and
                (natp (fq468-weight-accounting-pin 'issued-seen k outs))
                (natp (fq468-weight-accounting-pin 'consumed-seen k outs))
                (natp (fq468-weight-accounting-pin 'accepted-seen k outs))))
  :hints (("Goal" :in-theory (enable fq468-weight-accounting-state)))
  :rule-classes nil))

(defun fq468-weight-accounting-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-weight-accounting-clock k envs outs)
         (fq468-weight-accounting-window (1- n) (+ 2 k) envs outs))))

(defun fq468-weight-accepted-request-addresses (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-weight-accepted-request-addresses (1- n) (+ 2 k) outs)))
      (if (equal (fq468-weight-accounting-pin 'issue-seen k outs) 1)
          (cons (fq468-weight-accounting-pin 'address k outs) rest)
        rest))))

(defun fq468-weight-transfer-count (key n k outs)
  (if (zp n)
      0
    (+ (if (equal (fq468-weight-accounting-pin key k outs) 1) 1 0)
       (fq468-weight-transfer-count key (1- n) (+ 2 k) outs))))

(local (defthm fq468-weight-empty-addresses
  (equal (fq468-ddr-contiguous-addresses 0 first) nil)
  :hints (("Goal" :in-theory (enable fq468-ddr-contiguous-addresses)))))

(defthm fq468-g50-weight-addresses-and-transfer-counts-follow-the-live-prefix
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (issued (fq468-weight-accounting-pin 'issued-seen k outs))
         (consumed (fq468-weight-accounting-pin 'consumed-seen k outs))
         (accepted (fq468-weight-accounting-pin 'accepted-seen k outs))
         (issues (fq468-weight-transfer-count 'issue-seen n k outs))
         (receives (fq468-weight-transfer-count 'receive-seen n k outs))
         (retires (fq468-weight-transfer-count 'retire-seen n k outs)))
    (implies (and (fq468-weight-accounting-state base k outs)
                  (fq468-weight-accounting-window n k envs outs))
             (and (fq468-weight-accounting-state base end outs)
                  (equal (fq468-weight-accounting-pin 'issued-seen end outs) (+ issued issues))
                  (equal (fq468-weight-accounting-pin 'consumed-seen end outs) (+ consumed receives))
                  (equal (fq468-weight-accounting-pin 'accepted-seen end outs) (+ accepted retires))
                  (equal (fq468-weight-accepted-request-addresses n k outs)
                         (fq468-ddr-contiguous-addresses issues (+ base issued))))))
  :hints (("Goal"
           :induct (fq468-weight-accounting-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-weight-accounting-window fq468-weight-accepted-request-addresses
                            fq468-weight-transfer-count fq468-after-clocks)
                           (fq468-weight-accounting-state fq468-weight-accounting-clock
                            fq468-weight-accounting-pin fq468-ddr-contiguous-addresses))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq468-weight-state-counters-are-natural (outs (fq468-outputs envs initst)))))
          ("Subgoal *1/2"
           :use (fq468-g50-weight-accounting-preserves-the-group-and-advances-the-counters
                 (:instance fq468-weight-live-strobes-are-binary (outs (fq468-outputs envs initst))))
           :in-theory (enable fq468-ddr-contiguous-addresses)
           :do-not-induct t))
  :rule-classes nil)
