(in-package "SV")

(include-book "embedding-auth-transfer-ordinals" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-owned-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-auth-response-history-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-auth-response-history-clock k envs outs)
         (fq468-auth-response-history-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-auth-sampled-history-controls-follow-the-counted-transfers
  (let* ((outs (fq468-outputs envs initst))
         (dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs)))
    (implies (or (fq468-auth-request-history-clock k envs outs)
                 (fq468-auth-response-history-clock k envs outs))
             (and (equal dispatch (if (equal dispatch 1) 1 0))
                  (equal retire (if (equal retire 1) 1 0)))))
  :hints (("Goal" :use fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits
           :in-theory (e/d (fq468-auth-request-history-clock fq468-auth-response-history-clock)
                           (fq468-auth-healthy-queue-clock fq468-auth-queue-control-pin fq468-outputs))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-counted-dispatches-derive-request-survival-and-rank
  (let* ((outs (fq468-outputs envs initst))
         (dispatches (fq468-auth-transfer-count 'dispatch-seen n k outs)))
    (implies (and (natp rank) (<= dispatches rank)
                  (fq468-auth-request-history-window n k envs outs))
             (and (fq468-auth-request-survives n k rank envs outs)
                  (equal (fq468-auth-request-rank-after n k rank outs) (- rank dispatches)))))
  :hints (("Goal"
           :induct (fq468-auth-request-rank-after n k rank (fq468-outputs envs initst))
           :in-theory (e/d (fq468-auth-request-history-window fq468-auth-transfer-count
                            fq468-auth-request-rank-after fq468-auth-request-survives)
                           (fq468-auth-request-history-clock fq468-auth-queue-control-pin fq468-outputs))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-auth-sampled-history-controls-follow-the-counted-transfers
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-counted-retirements-derive-response-survival-and-rank
  (let* ((outs (fq468-outputs envs initst))
         (retirements (fq468-auth-transfer-count 'retire-seen n k outs)))
    (implies (and (natp rank) (<= retirements rank)
                  (fq468-auth-response-history-window n k envs outs))
             (and (fq468-auth-response-survives n k rank envs outs)
                  (equal (fq468-auth-response-rank-after n k rank outs) (- rank retirements)))))
  :hints (("Goal"
           :induct (fq468-auth-response-rank-after n k rank (fq468-outputs envs initst))
           :in-theory (e/d (fq468-auth-response-history-window fq468-auth-transfer-count
                            fq468-auth-response-rank-after fq468-auth-response-survives)
                           (fq468-auth-response-history-clock fq468-auth-queue-control-pin fq468-outputs))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-auth-sampled-history-controls-follow-the-counted-transfers
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-auth-ordinal-clock-offset-is-twice-the-clock-count
  (implies (and (natp offset) (natp k))
           (equal (fq468-after-clocks offset k) (+ k (* 2 offset))))
  :hints (("Goal" :induct (fq468-after-clocks offset k)))
  :rule-classes nil))

(local (defthm fq468-auth-ordinal-clocks-meet-across-a-counted-interval
  (implies (and (natp early) (natp late) (< early late) (natp k))
           (equal (fq468-after-clocks (- (- late early) 1) (+ 2 (fq468-after-clocks early k)))
                  (fq468-after-clocks late k)))
  :hints (("Goal"
           :use ((:instance fq468-auth-ordinal-clock-offset-is-twice-the-clock-count (offset early))
                 (:instance fq468-auth-ordinal-clock-offset-is-twice-the-clock-count (offset late))
                 (:instance fq468-auth-ordinal-clock-offset-is-twice-the-clock-count
                   (offset (- (- late early) 1)) (k (+ 2 (fq468-after-clocks early k)))))
           :in-theory (disable fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-ordinal-request-window-from-the-counted-dispatches
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 k))
         (dispatch (fq468-after-clocks n first))
         (dispatches (fq468-auth-transfer-count 'dispatch-seen n first outs)))
    (implies (and (fq468-auth-request-history-clock k envs outs)
                  (fq468-auth-request-head-agrees k outs)
                  (equal (fq468-auth-queue-control-pin 'admit-seen k outs) 1)
                  (fq468-auth-request-history-window n first envs outs)
                  (fq468-auth-request-history-clock dispatch envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen dispatch outs) 1)
                  (equal dispatches (- (fq468-auth-queue-control-pin 'req-count-seen k outs)
                                       (fq468-auth-queue-control-pin 'dispatch-seen k outs))))
             (fq468-auth-admission-to-dispatch-window n k envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-counted-dispatches-derive-request-survival-and-rank
                    (k (+ 2 k)) (rank (fq468-auth-transfer-count 'dispatch-seen n (+ 2 k) (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-auth-admission-to-dispatch-window)
                           (fq468-auth-transfer-count fq468-auth-request-history-clock fq468-auth-request-history-window
                            fq468-auth-request-head-agrees fq468-auth-queue-control-pin fq468-outputs
                            fq468-after-clocks fq468-auth-request-survives fq468-auth-request-rank-after))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-ordinal-response-window-from-the-counted-retirements
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 k))
         (retire (fq468-after-clocks n first))
         (retirements (fq468-auth-transfer-count 'retire-seen n first outs)))
    (implies (and (fq468-auth-response-history-clock k envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen k outs) 1)
                  (fq468-auth-response-history-window n first envs outs)
                  (fq468-auth-response-history-clock retire envs outs)
                  (equal retirements (- (fq468-auth-queue-control-pin 'rsp-count-seen k outs)
                                        (fq468-auth-queue-control-pin 'retire-seen k outs))))
             (fq468-auth-dispatch-to-response-head-window n k envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-counted-retirements-derive-response-survival-and-rank
                    (k (+ 2 k)) (rank (fq468-auth-transfer-count 'retire-seen n (+ 2 k) (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-auth-dispatch-to-response-head-window)
                           (fq468-auth-transfer-count fq468-auth-response-history-clock fq468-auth-response-history-window
                            fq468-auth-queue-control-pin fq468-outputs fq468-after-clocks
                            fq468-auth-response-survives fq468-auth-response-rank-after))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-auth-retirement-derives-the-ordered-transaction-windows
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (admit (fq468-after-clocks a k))
         (dispatch (fq468-after-clocks d k))
         (request-clocks (- (- d a) 1))
         (response-clocks (- (- n d) 1)))
    (implies (and (natp n) (natp k)
                  (equal a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
                  (equal d (fq468-auth-transfer-offset 'dispatch-seen n k rank outs))
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-auth-healthy-queue-window n k envs outs)
                  (fq468-auth-healthy-queue-clock retire envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (fq468-auth-request-history-clock admit envs outs)
                  (fq468-auth-request-head-agrees admit outs)
                  (fq468-auth-request-history-window request-clocks (+ 2 admit) envs outs)
                  (fq468-auth-request-history-clock dispatch envs outs)
                  (fq468-auth-response-history-clock dispatch envs outs)
                  (fq468-auth-response-history-window response-clocks (+ 2 dispatch) envs outs)
                  (fq468-auth-response-history-clock retire envs outs))
             (and (equal (fq468-after-clocks request-clocks (+ 2 admit)) dispatch)
                  (equal (fq468-after-clocks response-clocks (+ 2 dispatch)) retire)
                  (fq468-auth-admission-to-dispatch-window request-clocks admit envs outs)
                  (fq468-auth-dispatch-to-response-head-window response-clocks dispatch envs outs))))
  :hints (("Goal"
           :use (fq468-g50-auth-retirement-selects-its-earlier-admission-and-dispatch
                 fq468-g50-auth-retirement-ordinals-determine-intervening-ranks
                 (:instance fq468-auth-ordinal-clocks-meet-across-a-counted-interval (early a) (late d))
                 (:instance fq468-auth-ordinal-clocks-meet-across-a-counted-interval (early d) (late n))
                 (:instance fq468-auth-ordinal-request-window-from-the-counted-dispatches
                   (k (fq468-after-clocks a k)) (n (- (- d a) 1)))
                 (:instance fq468-auth-ordinal-response-window-from-the-counted-retirements
                   (k (fq468-after-clocks d k)) (n (- (- n d) 1))))
           :in-theory (disable fq468-auth-transfer-offset fq468-auth-transfer-count fq468-after-clocks
                               fq468-outputs fq468-auth-queue-control-pin
                               fq468-auth-healthy-queue-clock fq468-auth-healthy-queue-window
                               fq468-auth-request-history-clock fq468-auth-request-history-window
                               fq468-auth-request-head-agrees fq468-auth-response-history-clock
                               fq468-auth-response-history-window fq468-auth-admission-to-dispatch-window
                               fq468-auth-dispatch-to-response-head-window)
           :do-not-induct t))
  :rule-classes nil)
