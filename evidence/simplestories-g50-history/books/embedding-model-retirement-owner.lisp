(in-package "SV")

(include-book "embedding-model-ordinal-alignment" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-transfer-ordinals" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-model-alignment-window-includes-the-authenticated-queue-window
  (implies (fq468-model-alignment-window n k envs outs)
           (fq468-auth-healthy-queue-window n k envs outs))
  :hints (("Goal" :induct (fq468-model-alignment-window n k envs outs)
           :in-theory (e/d (fq468-model-alignment-window fq468-auth-healthy-queue-window
                            fq468-model-alignment-clock)
                           (fq468-g50-owner-clock fq468-auth-healthy-queue-clock fq468-clock
                            fq468-model-transfer-pin unsigned-byte-p))))
  :rule-classes nil)

(local (defthm fq468-model-alignment-window-splits-at-a-sampled-transfer
  (implies (and (natp n) (natp extra)
                (fq468-model-alignment-window (+ n 1 extra) k envs outs))
           (let ((edge (fq468-after-clocks n k)))
             (and (fq468-model-alignment-window n k envs outs)
                  (fq468-model-alignment-clock edge envs outs)
                  (fq468-model-alignment-window extra (+ 2 edge) envs outs))))
  :hints (("Goal" :induct (fq468-model-alignment-window n k envs outs)
           :in-theory (e/d (fq468-model-alignment-window fq468-after-clocks)
                           (fq468-model-alignment-clock))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-model-alignment-window-qualifies-both-sides-of-an-earlier-edge
  (implies (and (natp a) (natp n) (< a n)
                (fq468-model-alignment-window n k envs outs))
           (let ((edge (fq468-after-clocks a k)))
             (and (fq468-model-alignment-window a k envs outs)
                  (fq468-model-alignment-clock edge envs outs)
                  (fq468-model-alignment-window (- (- n a) 1) (+ 2 edge) envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-model-alignment-window-splits-at-a-sampled-transfer
                   (n a) (extra (- (- n a) 1))))
           :in-theory (disable fq468-model-alignment-window fq468-model-alignment-clock fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-owner-count-follows-the-aligned-transfers
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-owner-pin 'count-seen k outs))
         (push (fq468-owner-pin 'push-seen k outs))
         (pop (fq468-owner-pin 'pop-seen k outs))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-clock k envs outs))
             (and (fq468-g50-owner-clock k envs outs)
                  (fq468-g50-owner-ring-ok (+ 2 k) outs)
                  (fq468-model-aligned-occupancy (+ 2 k) outs)
                  (natp push) (<= pop count)
                  (implies (equal push 1) (< count 16))
                  (equal push (fq468-auth-queue-control-pin 'admit-seen k outs))
                  (equal pop (if (equal retire 1) 1 0))
                  (equal (fq468-owner-pin 'count-seen (+ 2 k) outs) (+ (- count pop) push)))))
  :hints (("Goal"
           :use (fq468-g50-model-alignment-is-preserved-across-admission-dispatch-and-retirement
                 fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits)
           :in-theory (e/d (fq468-model-alignment-clock fq468-model-aligned-occupancy
                            fq468-g50-owner-clock fq468-owner-transfers-ok unsigned-byte-p integer-range-p)
                           (fq468-g50-owner-ring-ok fq468-auth-healthy-queue-clock fq468-clock
                            fq468-owner-pin fq468-auth-queue-control-pin fq468-model-transfer-pin fq468-outputs))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-retained-owner-rank-is-live-after-an-aligned-edge
  (let* ((outs (fq468-outputs envs initst))
         (pop (fq468-owner-pin 'pop-seen k outs)))
    (implies (and (fq468-owner-position-live rank k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-clock k envs outs)
                  (<= pop rank))
             (fq468-owner-position-live (- rank pop) (+ 2 k) outs)))
  :hints (("Goal" :use fq468-model-owner-count-follows-the-aligned-transfers
           :in-theory (e/d (fq468-owner-position-live unsigned-byte-p integer-range-p)
                           (fq468-g50-owner-ring-ok fq468-model-aligned-occupancy fq468-model-alignment-clock
                            fq468-owner-pin fq468-outputs))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-live-owner-position-has-a-natural-rank-and-valid-ring
  (implies (fq468-owner-position-live rank k outs)
           (and (natp rank) (fq468-g50-owner-ring-ok k outs)))
  :hints (("Goal" :in-theory (enable fq468-owner-position-live unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm fq468-g50-owner-survival-follows-the-authenticated-retirement-count
  (let* ((outs (fq468-outputs envs initst))
         (retirements (fq468-auth-transfer-count 'retire-seen n k outs)))
    (implies (and (fq468-owner-position-live rank k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-window n k envs outs)
                  (<= retirements rank))
             (and (fq468-owner-survives n k rank envs outs)
                  (equal (fq468-owner-rank-after n k rank outs) (- rank retirements)))))
  :hints (("Goal"
           :induct (fq468-owner-rank-after n k rank (fq468-outputs envs initst))
           :in-theory (e/d (fq468-owner-rank-after fq468-owner-survives
                            fq468-model-alignment-window fq468-auth-transfer-count)
                           (fq468-outputs fq468-owner-position-live
                            fq468-g50-owner-clock fq468-model-alignment-clock fq468-g50-owner-ring-ok
                            fq468-model-aligned-occupancy fq468-owner-pin fq468-auth-queue-control-pin))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-model-owner-count-follows-the-aligned-transfers
                 fq468-model-retained-owner-rank-is-live-after-an-aligned-edge
                 (:instance fq468-model-live-owner-position-has-a-natural-rank-and-valid-ring
                   (outs (fq468-outputs envs initst))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use ((:instance fq468-model-live-owner-position-has-a-natural-rank-and-valid-ring
                   (outs (fq468-outputs envs initst))))))
  :rule-classes nil)

(local (defthm fq468-model-tail-owner-becomes-the-head-after-the-counted-retirements
  (let* ((outs (fq468-outputs envs initst))
         (rank (- (fq468-owner-pin 'count-seen k outs) (fq468-owner-pin 'pop-seen k outs))))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                  (fq468-model-alignment-window n (+ 2 k) envs outs)
                  (equal (fq468-auth-transfer-count 'retire-seen n (+ 2 k) outs) rank))
             (fq468-owner-request-reaches-response-head n k envs outs)))
  :hints (("Goal"
           :use (fq468-model-owner-count-follows-the-aligned-transfers
                 (:instance fq468-g50-owner-survival-follows-the-authenticated-retirement-count
                   (k (+ 2 k))
                   (rank (- (fq468-owner-pin 'count-seen k (fq468-outputs envs initst))
                            (fq468-owner-pin 'pop-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-owner-request-reaches-response-head fq468-owner-position-live
                            unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-g50-owner-ring-ok fq468-owner-survives fq468-owner-rank-after
                            fq468-model-alignment-window fq468-model-alignment-clock fq468-model-aligned-occupancy
                            fq468-auth-transfer-count fq468-owner-pin fq468-auth-queue-control-pin fq468-g50-owner-clock))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-owners-count-the-live-admissions-since-empty
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k)))
    (implies (and (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-model-alignment-window n k envs outs))
             (and (fq468-g50-owner-ring-ok end outs)
                  (fq468-model-aligned-occupancy end outs)
                  (equal (fq468-owner-pin 'count-seen end outs)
                         (- (fq468-auth-transfer-count 'admit-seen n k outs)
                            (fq468-auth-transfer-count 'retire-seen n k outs))))))
  :hints (("Goal"
           :use (fq468-g50-model-owner-and-authenticated-queues-remain-aligned-through-live-prefixes
                 fq468-g50-auth-queue-counts-are-the-difference-of-transfer-totals
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-model-aligned-occupancy)
                           (fq468-g50-owner-ring-ok fq468-model-alignment-window fq468-model-transfers-align
                            fq468-auth-healthy-queue-window fq468-auth-transfer-count fq468-outputs
                            fq468-after-clocks fq468-owner-pin fq468-auth-queue-control-pin))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-model-clock-count-measures-two-samples-per-step
  (implies (and (natp n) (natp k))
           (equal (fq468-after-clocks n k) (+ k (* 2 n))))
  :hints (("Goal" :induct (fq468-after-clocks n k)))
  :rule-classes nil))

(local (defthm fq468-model-admission-suffix-reaches-the-same-retirement-clock
  (implies (and (natp a) (natp n) (< a n) (natp k))
           (equal (fq468-after-clocks (- (- n a) 1) (+ 2 (fq468-after-clocks a k)))
                  (fq468-after-clocks n k)))
  :hints (("Goal"
           :use (fq468-model-clock-count-measures-two-samples-per-step
                 (:instance fq468-model-clock-count-measures-two-samples-per-step (n a))
                 (:instance fq468-model-clock-count-measures-two-samples-per-step
                   (n (- (- n a) 1)) (k (+ 2 (fq468-after-clocks a k)))))
           :in-theory (disable fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-tracked-model-admission-records-a-binary-owner
  (implies (fq468-owner-request-reaches-response-head n k envs outs)
           (or (equal (fq468-owner-pin 'layer-seen k outs) 0)
               (equal (fq468-owner-pin 'layer-seen k outs) 1)))
  :hints (("Goal"
           :in-theory (e/d (fq468-owner-request-reaches-response-head fq468-g50-owner-clock
                            unsigned-byte-p integer-range-p)
                           (fq468-g50-owner-ring-ok fq468-owner-survives fq468-owner-rank-after
                            fq468-owner-pin fq468-owner-transfers-ok fq468-clock lhs-eval-zx nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-authenticated-retirement-matches-the-admitted-owner
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (admission (fq468-after-clocks a k))
         (clocks (- (- n a) 1)))
    (implies (and (natp n) (natp k)
                  (equal a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-g50-owner-ring-ok k outs)
                  (fq468-model-aligned-occupancy k outs)
                  (fq468-model-alignment-window n k envs outs)
                  (fq468-auth-healthy-queue-clock retire envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1))
             (and (equal (fq468-after-clocks clocks (+ 2 admission)) retire)
                  (fq468-owner-request-reaches-response-head clocks admission envs outs)
                  (equal (logbitp (fq468-owner-pin 'read-seen retire outs)
                                  (fq468-owner-pin 'owners-seen retire outs))
                         (equal (fq468-owner-pin 'layer-seen admission outs) 1)))))
  :hints (("Goal"
           :use (fq468-g50-auth-retirement-selects-its-earlier-admission-and-dispatch
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-model-alignment-window-qualifies-both-sides-of-an-earlier-edge
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-model-owners-count-the-live-admissions-since-empty (n a))
                 (:instance fq468-auth-transfer-count-after-a-prefix-clock
                   (early a) (late n) (key 'retire-seen) (outs (fq468-outputs envs initst)))
                 (:instance fq468-model-owner-count-follows-the-aligned-transfers (k (fq468-after-clocks a k)))
                 (:instance fq468-model-tail-owner-becomes-the-head-after-the-counted-retirements
                   (k (fq468-after-clocks a k)) (n (- (- n a) 1)))
                 (:instance fq468-model-admission-suffix-reaches-the-same-retirement-clock)
                 (:instance fq468-g50-accepted-model-request-keeps-its-owner-at-the-response-head
                   (k (fq468-after-clocks a k)) (n (- (- n a) 1))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-auth-transfer-count
                               fq468-auth-transfer-offset fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock
                               fq468-model-aligned-occupancy fq468-model-alignment-clock fq468-model-alignment-window
                               fq468-g50-owner-ring-ok fq468-owner-request-reaches-response-head fq468-g50-owner-clock
                               fq468-owner-pin fq468-auth-queue-control-pin logbitp)
           :do-not-induct t))
  :rule-classes nil)
