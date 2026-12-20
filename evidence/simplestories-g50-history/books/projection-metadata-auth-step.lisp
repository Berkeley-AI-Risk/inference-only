(in-package "SV")

(include-book "projection-layer-authenticated-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(defund fq468-projection-image-metadata-agrees (image)
  (and (<= 213744 (len image))
       (equal (take 1824 (nthcdr 211920 image)) *fq468-pinned-projection-metadata-words*)))

(defthm fq468-projection-image-agreement-selects-the-pinned-word
  (implies (and (fq468-projection-image-metadata-agrees image)
                (natp address) (<= 211920 address) (< address 213744))
           (equal (nth address image)
                  (nth (- address 211920) *fq468-pinned-projection-metadata-words*)))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-take
                   (acl2::n 1824) (acl2::i (- address 211920)) (acl2::l (nthcdr 211920 image)))
                 (:instance acl2::nth-of-nthcdr
                   (acl2::n (- address 211920)) (acl2::m 211920) (acl2::x image)))
           :in-theory (e/d (fq468-projection-image-metadata-agrees)
                           (acl2::nth-of-take acl2::nth-of-nthcdr take nthcdr nth))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-metadata-auth-retirement-is-bounded-by-earlier-admissions
  (let* ((outs (fq468-outputs envs initst))
         (clock (fq468-after-clocks n k))
         (retire (fq468-auth-queue-control-pin 'retire-seen clock outs))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs)))
    (implies (and (fq468-model-auth-empty-anchor k outs)
                  (fq468-model-alignment-window n k envs outs)
                  (fq468-auth-healthy-queue-clock clock envs outs))
             (and (natp rank)
                  (<= (+ rank (if (equal retire 1) 1 0))
                      (len (fq468-auth-admission-tickets n k outs)))
                  (implies (equal retire 1)
                           (< 0 (fq468-owner-pin 'count-seen clock outs))))))
  :hints (("Goal"
           :use (fq468-g50-model-owner-and-authenticated-queues-remain-aligned-through-live-prefixes
                 fq468-g50-auth-queue-counts-are-the-difference-of-transfer-totals
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-auth-queue-counts-follow-the-sampled-transfer-bits
                   (k (fq468-after-clocks n k))))
           :in-theory (e/d (fq468-model-auth-empty-anchor fq468-model-aligned-occupancy)
                           (fq468-outputs fq468-after-clocks fq468-auth-healthy-queue-clock
                            fq468-auth-healthy-queue-window fq468-model-alignment-window
                            fq468-g50-owner-ring-ok fq468-model-transfers-align
                            fq468-auth-queue-control-pin fq468-owner-pin fq468-auth-transfer-count
                            fq468-auth-admission-tickets))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-projection-metadata-auth-step (n k envs outs)
  (let* ((clock (fq468-after-clocks n k))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (a (fq468-auth-transfer-offset 'admit-seen n k rank outs))
         (d (fq468-auth-transfer-offset 'dispatch-seen n k rank outs)))
    (and (natp n)
         (fq468-model-auth-empty-anchor k outs)
         (fq468-model-alignment-window n k envs outs)
         (fq468-auth-healthy-queue-clock clock envs outs)
         (fq468-layer-auth-response-clock clock envs outs)
         (equal (fq468-model-arbiter-pin 'terminal-seen clock outs) 0)
         (implies (equal (fq468-layer-q2-pin :response 'push-seen clock outs) 1)
                  (fq468-layer-authenticated-metadata-return-window n k a d envs outs)))))

(local (defthm fq468-metadata-auth-response-step-uses-the-selected-ticket
  (let* ((outs (fq468-outputs envs initst))
         (clock (fq468-after-clocks n k))
         (retire (fq468-auth-queue-control-pin 'retire-seen clock outs))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (ticket (nth rank (fq468-auth-admission-tickets n k outs)))
         (a (fq468-auth-transfer-offset 'admit-seen n k rank outs)))
    (implies (fq468-projection-metadata-auth-step n k envs outs)
             (and (<= (+ rank (if (equal retire 1) 1 0))
                      (len (fq468-auth-admission-tickets n k outs)))
                  (equal (fq468-layer-q2-pin :response 'push-seen clock outs)
                         (if (and (equal retire 1) (car ticket)) 1 0))
                  (implies (equal retire 1)
                           (equal ticket (fq468-auth-admission-ticket (fq468-after-clocks a k) outs))))))
  :hints (("Goal"
           :use (fq468-metadata-auth-retirement-is-bounded-by-earlier-admissions
                 (:instance fq468-g50-authenticated-retirement-matches-the-admitted-owner
                   (a (fq468-auth-transfer-offset 'admit-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))
                        (fq468-outputs envs initst))))
                 (:instance fq468-auth-admission-ticket-at-rank-is-the-observed-admission
                   (outs (fq468-outputs envs initst))
                   (rank (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))))
                 (:instance fq468-g50-layer-response-push-is-the-authenticated-word-for-the-head-owner
                   (k (fq468-after-clocks n k))))
           :in-theory (e/d (fq468-projection-metadata-auth-step fq468-model-auth-empty-anchor
                            fq468-auth-admission-ticket)
                           (fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin
                            fq468-auth-transfer-count fq468-auth-transfer-offset fq468-auth-admission-tickets
                            fq468-model-alignment-window fq468-model-aligned-occupancy fq468-g50-owner-ring-ok
                            fq468-auth-healthy-queue-clock fq468-layer-auth-response-clock
                            fq468-layer-authenticated-metadata-return-window fq468-layer-q2-pin fq468-layer-q2-incoming
                            fq468-owner-request-reaches-response-head fq468-owner-pin fq468-model-arbiter-pin
                            fq468-model-service-pin fq468-auth-request-write-pin logbitp nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-metadata-checked-rom-address
  (let ((head (fq468-auth-rom-pin 'head-seen k outs)))
    (implies (fq468-first-projection-metadata-rom-request-clock k envs outs)
             (and (natp head) (<= 211920 head) (< head 211984))))
  :hints (("Goal" :in-theory (e/d (fq468-first-projection-metadata-rom-request-clock
                                   unsigned-byte-p integer-range-p)
                                  (fq468-auth-rom-pin fq468-clock
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   lhs-eval-zx nth nthcdr take logbitp))))
  :rule-classes nil))

(local (defthm fq468-projection-metadata-rom-head-is-the-authenticated-dispatch-head
  (equal (fq468-auth-rom-pin 'head-seen k outs)
         (fq468-auth-request-head-pin 'head-seen k outs))
  :hints (("Goal" :in-theory (enable fq468-auth-rom-pin fq468-auth-request-head-pin
                                    fq468-auth-metadata-rom-fsm-output-map fq468-auth-request-head-fsm-output-map)))))

(local (defthm fq468-g50-matching-layer-metadata-admission-is-in-the-checked-range
  (let* ((outs (fq468-outputs envs initst))
         (admission (fq468-after-clocks a k))
         (address (fq468-auth-request-write-pin 'address-seen admission outs)))
    (implies (fq468-layer-authenticated-metadata-return-window n k a d envs outs)
             (and (natp address) (<= 211920 address) (< address 211984))))
  :hints (("Goal"
           :use (fq468-g50-layer-push-selects-its-authenticated-layer-request
                 fq468-g50-auth-retirement-derives-the-ordered-transaction-windows
                 (:instance fq468-model-alignment-window-includes-the-authenticated-queue-window
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-tracked-admission-address-reaches-the-dispatch-register
                   (k (fq468-after-clocks a k)) (n (- (- d a) 1)))
                 (:instance fq468-projection-metadata-checked-rom-address
                   (k (fq468-after-clocks d k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-layer-authenticated-metadata-return-window fq468-model-auth-empty-anchor)
                           (fq468-outputs fq468-after-clocks fq468-first-projection-metadata-rom-request-clock
                            fq468-auth-rom-pin fq468-auth-request-head-pin fq468-auth-request-write-pin
                            fq468-auth-transfer-count fq468-auth-transfer-offset fq468-auth-queue-control-pin
                            fq468-g50-owner-ring-ok fq468-model-aligned-occupancy fq468-model-alignment-window
                            fq468-auth-healthy-queue-window fq468-auth-healthy-queue-clock
                            fq468-layer-auth-response-clock fq468-layer-auth-request-clock
                            fq468-layer-q2-pin fq468-layer-q2-incoming fq468-layer-q2-outgoing
                            fq468-auth-request-history-clock fq468-auth-request-head-agrees fq468-auth-request-history-window
                            fq468-auth-response-history-clock fq468-auth-response-history-window
                            fq468-auth-admission-to-dispatch-window fq468-auth-dispatch-to-response-head-window
                            fq468-metadata-latch-clock fq468-metadata-stall-window fq468-metadata-retirement-is-ready
                            unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-layer-metadata-word-of-the-admission-matches-the-image
  (let* ((outs (fq468-outputs envs initst))
         (admission (fq468-after-clocks a k))
         (retire (fq468-after-clocks n k))
         (address (fq468-auth-request-write-pin 'address-seen admission outs)))
    (implies (and (fq468-layer-authenticated-metadata-return-window n k a d envs outs)
                  (fq468-projection-image-metadata-agrees image))
             (equal (fq468-layer-q2-incoming :response retire outs)
                    (cons 0 (nth address image)))))
  :hints (("Goal"
           :use (fq468-g50-layer-response-enqueues-the-pinned-metadata-of-its-request
                 fq468-g50-matching-layer-metadata-admission-is-in-the-checked-range
                 fq468-g50-layer-push-selects-its-authenticated-layer-request
                 (:instance fq468-projection-image-agreement-selects-the-pinned-word
                   (address (fq468-auth-request-write-pin 'address-seen (fq468-after-clocks a k)
                                                         (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-layer-authenticated-metadata-return-window fq468-model-auth-empty-anchor)
                           (fq468-outputs fq468-after-clocks fq468-projection-image-metadata-agrees
                            fq468-first-projection-metadata-rom-request-clock fq468-auth-request-write-pin
                            fq468-auth-transfer-count fq468-auth-transfer-offset fq468-auth-queue-control-pin
                            fq468-g50-owner-ring-ok fq468-model-aligned-occupancy fq468-model-alignment-window
                            fq468-auth-healthy-queue-clock fq468-layer-auth-response-clock fq468-layer-auth-request-clock
                            fq468-layer-q2-pin fq468-layer-q2-incoming fq468-layer-q2-outgoing
                            fq468-auth-request-history-clock fq468-auth-request-head-agrees fq468-auth-request-history-window
                            fq468-auth-response-history-clock fq468-auth-response-history-window
                            fq468-metadata-latch-clock fq468-metadata-stall-window fq468-metadata-retirement-is-ready
                            unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-projection-metadata-auth-step-follows-the-shared-ticket
  (let* ((outs (fq468-outputs envs initst))
         (clock (fq468-after-clocks n k))
         (retire (fq468-auth-queue-control-pin 'retire-seen clock outs))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (tickets (fq468-auth-admission-tickets n k outs))
         (ticket (nth rank tickets)))
    (implies (and (fq468-projection-metadata-auth-step n k envs outs)
                  (fq468-projection-image-metadata-agrees image))
             (and (<= (+ rank (if (equal retire 1) 1 0)) (len tickets))
                  (equal (fq468-layer-q2-pin :response 'push-seen clock outs)
                         (if (and (equal retire 1) (car ticket)) 1 0))
                  (implies (and (equal retire 1) (car ticket))
                           (equal (fq468-layer-q2-incoming :response clock outs)
                                  (cons 0 (nth (cdr ticket) image)))))))
  :hints (("Goal"
           :use (fq468-metadata-auth-response-step-uses-the-selected-ticket
                 (:instance fq468-g50-layer-metadata-word-of-the-admission-matches-the-image
                   (a (fq468-auth-transfer-offset 'admit-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))
                        (fq468-outputs envs initst)))
                   (d (fq468-auth-transfer-offset 'dispatch-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))
                        (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-projection-metadata-auth-step fq468-auth-admission-ticket)
                           (fq468-outputs fq468-after-clocks fq468-projection-image-metadata-agrees
                            fq468-auth-queue-control-pin fq468-auth-transfer-count fq468-auth-transfer-offset
                            fq468-auth-admission-tickets fq468-model-auth-empty-anchor fq468-model-alignment-window
                            fq468-auth-healthy-queue-clock fq468-layer-auth-response-clock fq468-model-arbiter-pin
                            fq468-layer-authenticated-metadata-return-window fq468-auth-request-write-pin
                            fq468-layer-q2-pin fq468-layer-q2-incoming fq468-owner-pin nth))
           :do-not-induct t))
  :rule-classes nil)

