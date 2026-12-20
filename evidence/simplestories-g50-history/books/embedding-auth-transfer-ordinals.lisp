(in-package "SV")

(include-book "embedding-auth-response-order" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-auth-healthy-queue-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-auth-healthy-queue-clock k envs outs)
         (fq468-auth-healthy-queue-window (1- n) (+ 2 k) envs outs))))

(defun fq468-auth-transfer-count (key n k outs)
  (if (zp n)
      0
    (+ (if (equal (fq468-auth-queue-control-pin key k outs) 1) 1 0)
       (fq468-auth-transfer-count key (1- n) (+ 2 k) outs))))

; Return the number of clocks from K before the selected transfer, or N
; if the observed window ends before that transfer.
(defun fq468-auth-transfer-offset (key n k rank outs)
  (if (zp n)
      0
    (if (equal (fq468-auth-queue-control-pin key k outs) 1)
        (if (zp rank)
            0
          (+ 1 (fq468-auth-transfer-offset key (1- n) (+ 2 k) (1- rank) outs)))
      (+ 1 (fq468-auth-transfer-offset key (1- n) (+ 2 k) rank outs)))))

(local (defthm fq468-auth-transfer-clock-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits
  (let* ((outs (fq468-outputs envs initst))
         (admit (fq468-auth-queue-control-pin 'admit-seen k outs))
         (dispatch (fq468-auth-queue-control-pin 'dispatch-seen k outs))
         (retire (fq468-auth-queue-control-pin 'retire-seen k outs))
         (requests (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (responses (fq468-auth-queue-control-pin 'rsp-count-seen k outs)))
    (implies (fq468-auth-healthy-queue-clock k envs outs)
             (and (equal admit (if (equal admit 1) 1 0))
                  (equal dispatch (if (equal dispatch 1) 1 0))
                  (equal retire (if (equal retire 1) 1 0))
                  (natp requests) (natp responses)
                  (<= dispatch requests) (<= retire responses)
                  (equal (fq468-auth-queue-control-pin 'req-count-seen (+ 2 k) outs)
                         (+ (- requests dispatch) admit))
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen (+ 2 k) outs)
                         (+ (- responses retire) dispatch)))))
  :hints (("Goal"
           :use (fq468-auth-transfer-clock-indices
                 (:instance fq468-g50-auth-service-transfers-advance-both-physical-queues
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-auth-healthy-queue-clock fq468-auth-queue-control-pin
                            fq468-service-queue-shape fq468-service-queue-legal-transfer
                            fq468-service-queue-advance fq468-outputs fq468-clock
                            fq468-auth-queue-control-fsm-output-map unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-auth-queue-counts-are-the-difference-of-transfer-totals
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (admissions (fq468-auth-transfer-count 'admit-seen n k outs))
         (dispatches (fq468-auth-transfer-count 'dispatch-seen n k outs))
         (retirements (fq468-auth-transfer-count 'retire-seen n k outs))
         (requests (fq468-auth-queue-control-pin 'req-count-seen k outs))
         (responses (fq468-auth-queue-control-pin 'rsp-count-seen k outs)))
    (implies (and (integerp requests) (integerp responses)
                  (fq468-auth-healthy-queue-window n k envs outs))
             (and (equal (fq468-auth-queue-control-pin 'req-count-seen end outs)
                         (+ requests (- admissions dispatches)))
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen end outs)
                         (+ responses (- dispatches retirements))))))
  :hints (("Goal"
           :induct (fq468-auth-healthy-queue-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-auth-healthy-queue-window fq468-auth-transfer-count fq468-after-clocks)
                           (fq468-auth-healthy-queue-clock fq468-outputs fq468-auth-queue-control-pin))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-auth-transfer-offset-selects-the-exact-sampled-ordinal
  (let ((offset (fq468-auth-transfer-offset key n k rank outs)))
    (implies (and (natp n) (natp rank)
                  (< rank (fq468-auth-transfer-count key n k outs)))
             (and (natp offset) (< offset n)
                  (equal (fq468-auth-queue-control-pin key (fq468-after-clocks offset k) outs) 1)
                  (equal (fq468-auth-transfer-count key offset k outs) rank))))
  :hints (("Goal" :induct (fq468-auth-transfer-offset key n k rank outs)
           :in-theory (e/d (fq468-auth-transfer-offset fq468-auth-transfer-count fq468-after-clocks)
                           (fq468-auth-queue-control-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-auth-transfer-offset-is-stable-under-extension
  (implies (and (natp n) (natp extra) (natp rank)
                (< rank (fq468-auth-transfer-count key n k outs)))
           (equal (fq468-auth-transfer-offset key (+ n extra) k rank outs)
                  (fq468-auth-transfer-offset key n k rank outs)))
  :hints (("Goal" :induct (fq468-auth-transfer-offset key n k rank outs)
           :in-theory (e/d (fq468-auth-transfer-offset fq468-auth-transfer-count)
                           (fq468-auth-queue-control-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-auth-healthy-queue-window-qualifies-each-earlier-clock
  (implies (and (natp n) (natp extra)
                (fq468-auth-healthy-queue-window (+ 1 n extra) k envs outs))
           (and (fq468-auth-healthy-queue-window n k envs outs)
                (fq468-auth-healthy-queue-clock (fq468-after-clocks n k) envs outs)))
  :hints (("Goal" :induct (fq468-auth-healthy-queue-window n k envs outs)
           :in-theory (e/d (fq468-auth-healthy-queue-window)
                           (fq468-auth-healthy-queue-clock))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-auth-retirement-has-these-earlier-transfer-ordinals
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (retirements (fq468-auth-transfer-count 'retire-seen n k outs))
         (dispatches (fq468-auth-transfer-count 'dispatch-seen n k outs)))
    (implies (and (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-auth-healthy-queue-window n k envs outs)
                  (fq468-auth-healthy-queue-clock end envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen end outs) 1))
             (and (< retirements dispatches)
                  (< retirements (fq468-auth-transfer-count 'admit-seen n k outs)))))
  :hints (("Goal"
           :use (fq468-g50-auth-queue-counts-are-the-difference-of-transfer-totals
                 (:instance fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits
                   (k (fq468-after-clocks n k))))
           :in-theory (disable fq468-auth-healthy-queue-clock fq468-auth-healthy-queue-window
                               fq468-auth-transfer-count fq468-auth-queue-control-pin fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-dispatch-is-older-than-the-next-admission
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k)))
    (implies (and (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-auth-healthy-queue-window n k envs outs)
                  (fq468-auth-healthy-queue-clock end envs outs)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen end outs) 1))
             (< (fq468-auth-transfer-count 'dispatch-seen n k outs)
                (fq468-auth-transfer-count 'admit-seen n k outs))))
  :hints (("Goal"
           :use (fq468-g50-auth-queue-counts-are-the-difference-of-transfer-totals
                 (:instance fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits
                   (k (fq468-after-clocks n k))))
           :in-theory (disable fq468-auth-healthy-queue-clock fq468-auth-healthy-queue-window
                               fq468-auth-transfer-count fq468-auth-queue-control-pin fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-ordinal-below-a-prefix-is-selected-before-its-end
  (implies (and (natp n) (natp total) (<= n total) (natp rank)
                (< rank (fq468-auth-transfer-count key n k outs)))
           (< (fq468-auth-transfer-offset key total k rank outs) n))
  :hints (("Goal"
           :use (fq468-auth-transfer-offset-selects-the-exact-sampled-ordinal
                 (:instance fq468-auth-transfer-offset-is-stable-under-extension (extra (- total n))))
           :in-theory (disable fq468-auth-transfer-offset fq468-auth-transfer-count fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-auth-previous-prefix-qualifies-its-selected-sample
  (implies (and (natp n) (natp total) (< n total)
                (fq468-auth-healthy-queue-window total k envs outs))
           (and (fq468-auth-healthy-queue-window n k envs outs)
                (fq468-auth-healthy-queue-clock (fq468-after-clocks n k) envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-auth-healthy-queue-window-qualifies-each-earlier-clock (extra (- (- total n) 1))))
           :in-theory (disable fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-auth-retirement-selects-its-earlier-admission-and-dispatch
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (dispatch-offset (fq468-auth-transfer-offset 'dispatch-seen n k rank outs))
         (dispatch (fq468-after-clocks dispatch-offset k))
         (admit-offset (fq468-auth-transfer-offset 'admit-seen n k rank outs))
         (admit (fq468-after-clocks admit-offset k)))
    (implies (and (natp n)
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-auth-healthy-queue-window n k envs outs)
                  (fq468-auth-healthy-queue-clock retire envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1))
             (and (< admit-offset dispatch-offset) (< dispatch-offset n)
                  (equal (fq468-auth-queue-control-pin 'admit-seen admit outs) 1)
                  (equal (fq468-auth-queue-control-pin 'dispatch-seen dispatch outs) 1)
                  (equal (fq468-auth-transfer-count 'admit-seen admit-offset k outs) rank)
                  (equal (fq468-auth-transfer-count 'dispatch-seen dispatch-offset k outs) rank))))
  :hints (("Goal"
           :use (fq468-auth-retirement-has-these-earlier-transfer-ordinals
                 (:instance fq468-auth-transfer-offset-selects-the-exact-sampled-ordinal
                   (key 'dispatch-seen) (outs (fq468-outputs envs initst))
                   (rank (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))))
                 (:instance fq468-auth-transfer-offset-selects-the-exact-sampled-ordinal
                   (key 'admit-seen) (outs (fq468-outputs envs initst))
                   (rank (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))))
                 (:instance fq468-auth-previous-prefix-qualifies-its-selected-sample
                   (outs (fq468-outputs envs initst)) (total n)
                   (n (fq468-auth-transfer-offset 'dispatch-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst))))
                 (:instance fq468-auth-dispatch-is-older-than-the-next-admission
                   (n (fq468-auth-transfer-offset 'dispatch-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst))))
                 (:instance fq468-auth-ordinal-below-a-prefix-is-selected-before-its-end
                   (key 'admit-seen) (outs (fq468-outputs envs initst)) (total n)
                   (rank (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)))
                   (n (fq468-auth-transfer-offset 'dispatch-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst)))))
           :in-theory (disable fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock
                               fq468-auth-transfer-offset fq468-auth-transfer-count
                               fq468-auth-queue-control-pin fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-auth-transfer-count-splits-at-a-prefix
  (implies (and (natp n) (natp extra))
           (equal (fq468-auth-transfer-count key (+ n extra) k outs)
                  (+ (fq468-auth-transfer-count key n k outs)
                     (fq468-auth-transfer-count key extra (fq468-after-clocks n k) outs))))
  :hints (("Goal" :induct (fq468-auth-transfer-count key n k outs)
           :in-theory (e/d (fq468-auth-transfer-count fq468-after-clocks)
                           (fq468-auth-queue-control-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-auth-transfer-count-decomposes-at-one-clock
  (implies (posp n)
           (equal (fq468-auth-transfer-count key n k outs)
                  (+ (if (equal (fq468-auth-queue-control-pin key k outs) 1) 1 0)
                     (fq468-auth-transfer-count key (1- n) (+ 2 k) outs))))
  :hints (("Goal" :expand ((fq468-auth-transfer-count key n k outs))))
  :rule-classes nil))

(defthm fq468-auth-transfer-count-after-a-prefix-clock
  (let ((between (fq468-auth-transfer-count key (- (- late early) 1)
                                            (+ 2 (fq468-after-clocks early k)) outs))
        (on-early (if (equal (fq468-auth-queue-control-pin key (fq468-after-clocks early k) outs) 1) 1 0)))
    (implies (and (natp early) (natp late) (< early late))
             (equal between
                    (- (fq468-auth-transfer-count key late k outs)
                       (+ (fq468-auth-transfer-count key early k outs) on-early)))))
  :hints (("Goal"
           :use ((:instance fq468-auth-transfer-count-splits-at-a-prefix (n early) (extra (- late early)))
                 (:instance fq468-auth-transfer-count-decomposes-at-one-clock
                   (n (- late early)) (k (fq468-after-clocks early k))))
           :in-theory (disable fq468-auth-transfer-count fq468-after-clocks fq468-auth-queue-control-pin)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-auth-sample-exposes-occupancy-and-binary-controls-at-its-ordinal
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp offset) (natp n) (< offset n)
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-auth-healthy-queue-window n k envs outs))
             (let* ((sample (fq468-after-clocks offset k))
                    (admit (fq468-auth-transfer-count 'admit-seen offset k outs))
                    (dispatch (fq468-auth-transfer-count 'dispatch-seen offset k outs))
                    (retire (fq468-auth-transfer-count 'retire-seen offset k outs))
                    (dispatch-now (fq468-auth-queue-control-pin 'dispatch-seen sample outs))
                    (retire-now (fq468-auth-queue-control-pin 'retire-seen sample outs)))
               (and (equal (fq468-auth-queue-control-pin 'req-count-seen sample outs) (- admit dispatch))
                    (equal (fq468-auth-queue-control-pin 'rsp-count-seen sample outs) (- dispatch retire))
                    (equal dispatch-now (if (equal dispatch-now 1) 1 0))
                    (equal retire-now (if (equal retire-now 1) 1 0))))))
  :hints (("Goal"
           :use ((:instance fq468-auth-previous-prefix-qualifies-its-selected-sample
                   (n offset) (total n) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-auth-queue-counts-are-the-difference-of-transfer-totals (n offset))
                 (:instance fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits (k (fq468-after-clocks offset k))))
           :in-theory (disable fq468-auth-transfer-count fq468-after-clocks fq468-auth-queue-control-pin
                               fq468-auth-healthy-queue-clock fq468-auth-healthy-queue-window fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

; A simultaneous departure on the admission or dispatch edge is older than
; the selected transfer. The history that follows starts one clock later.
(defthm fq468-g50-auth-retirement-ordinals-determine-intervening-ranks
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
         (d (fq468-auth-transfer-offset 'dispatch-seen n k rank outs))
         (admit (fq468-after-clocks a k))
         (dispatch (fq468-after-clocks d k)))
    (implies (and (natp n)
                  (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
                  (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
                  (fq468-auth-healthy-queue-window n k envs outs)
                  (fq468-auth-healthy-queue-clock retire envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1))
             (and (equal (fq468-auth-transfer-count 'dispatch-seen (- (- d a) 1) (+ 2 admit) outs)
                         (- (fq468-auth-queue-control-pin 'req-count-seen admit outs)
                            (fq468-auth-queue-control-pin 'dispatch-seen admit outs)))
                  (equal (fq468-auth-transfer-count 'retire-seen (- (- n d) 1) (+ 2 dispatch) outs)
                         (- (fq468-auth-queue-control-pin 'rsp-count-seen dispatch outs)
                            (fq468-auth-queue-control-pin 'retire-seen dispatch outs))))))
  :hints (("Goal"
           :use (fq468-g50-auth-retirement-selects-its-earlier-admission-and-dispatch
                 (:instance fq468-auth-sample-exposes-occupancy-and-binary-controls-at-its-ordinal
                   (offset (fq468-auth-transfer-offset 'admit-seen n k
                             (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst))))
                 (:instance fq468-auth-sample-exposes-occupancy-and-binary-controls-at-its-ordinal
                   (offset (fq468-auth-transfer-offset 'dispatch-seen n k
                             (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst))))
                 (:instance fq468-auth-transfer-count-after-a-prefix-clock
                   (key 'dispatch-seen) (outs (fq468-outputs envs initst))
                   (early (fq468-auth-transfer-offset 'admit-seen n k
                            (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst)))
                   (late (fq468-auth-transfer-offset 'dispatch-seen n k
                           (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst))))
                 (:instance fq468-auth-transfer-count-after-a-prefix-clock
                   (key 'retire-seen) (outs (fq468-outputs envs initst)) (late n)
                   (early (fq468-auth-transfer-offset 'dispatch-seen n k
                            (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst)))))
           :in-theory (disable fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock
                               fq468-auth-transfer-count fq468-auth-transfer-offset fq468-auth-queue-control-pin
                               fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil)
