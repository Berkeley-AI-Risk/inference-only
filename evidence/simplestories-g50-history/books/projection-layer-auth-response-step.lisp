(in-package "SV")

(include-book "projection-layer-auth-request-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-layer-authenticated-word-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-model-auth-empty-anchor (k outs)
  (and (natp k)
       (equal (fq468-auth-queue-control-pin 'req-count-seen k outs) 0)
       (equal (fq468-auth-queue-control-pin 'rsp-count-seen k outs) 0)
       (fq468-g50-owner-ring-ok k outs)
       (fq468-model-aligned-occupancy k outs)))

(local (defthm fq468-auth-live-retirement-is-bounded-by-earlier-admissions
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

(defund fq468-layer-auth-response-step-window (n k bank-epoch envs outs image)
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
                  (fq468-layer-authenticated-weight-return-window
                   n k a d (nth 0 bank-epoch) (nth 1 bank-epoch) (nth 2 bank-epoch)
                   (nth 3 bank-epoch) (nth 4 bank-epoch) envs outs image)))))

(local (defthm fq468-layer-auth-response-step-uses-the-selected-ticket
  (let* ((outs (fq468-outputs envs initst))
         (clock (fq468-after-clocks n k))
         (retire (fq468-auth-queue-control-pin 'retire-seen clock outs))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (ticket (nth rank (fq468-auth-admission-tickets n k outs)))
         (a (fq468-auth-transfer-offset 'admit-seen n k rank outs)))
    (implies (fq468-layer-auth-response-step-window n k bank-epoch envs outs image)
             (and (<= (+ rank (if (equal retire 1) 1 0))
                      (len (fq468-auth-admission-tickets n k outs)))
                  (equal (fq468-layer-q2-pin :response 'push-seen clock outs)
                         (if (and (equal retire 1) (car ticket)) 1 0))
                  (implies (equal retire 1)
                           (equal ticket (fq468-auth-admission-ticket (fq468-after-clocks a k) outs))))))
  :hints (("Goal"
           :use (fq468-auth-live-retirement-is-bounded-by-earlier-admissions
                 (:instance fq468-g50-authenticated-retirement-matches-the-admitted-owner
                   (a (fq468-auth-transfer-offset 'admit-seen n k
                        (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))
                        (fq468-outputs envs initst))))
                 (:instance fq468-auth-admission-ticket-at-rank-is-the-observed-admission
                   (outs (fq468-outputs envs initst))
                   (rank (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))))
                 (:instance fq468-g50-layer-response-push-is-the-authenticated-word-for-the-head-owner
                   (k (fq468-after-clocks n k))))
           :in-theory (e/d (fq468-layer-auth-response-step-window fq468-model-auth-empty-anchor
                            fq468-auth-admission-ticket)
                           (fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin
                            fq468-auth-transfer-count fq468-auth-transfer-offset fq468-auth-admission-tickets
                            fq468-model-alignment-window fq468-model-aligned-occupancy fq468-g50-owner-ring-ok
                            fq468-auth-healthy-queue-clock fq468-layer-auth-response-clock
                            fq468-layer-authenticated-weight-return-window fq468-layer-q2-pin fq468-layer-q2-incoming
                            fq468-owner-request-reaches-response-head fq468-owner-pin fq468-model-arbiter-pin
                            fq468-model-service-pin fq468-auth-request-write-pin logbitp nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-layer-response-step-follows-the-shared-authenticated-ticket
  (let* ((outs (fq468-outputs envs initst))
         (clock (fq468-after-clocks n k))
         (retire (fq468-auth-queue-control-pin 'retire-seen clock outs))
         (rank (fq468-auth-transfer-count 'retire-seen n k outs))
         (tickets (fq468-auth-admission-tickets n k outs))
         (ticket (nth rank tickets))
         (word (nth (cdr ticket) image)))
    (implies (fq468-layer-auth-response-step-window n k bank-epoch envs outs image)
             (and (<= (+ rank (if (equal retire 1) 1 0)) (len tickets))
                  (equal (fq468-layer-q2-pin :response 'push-seen clock outs)
                         (if (and (equal retire 1) (car ticket)) 1 0))
                  (implies (and (equal retire 1) (car ticket))
                           (and (unsigned-byte-p 256 word)
                                (equal (fq468-layer-q2-incoming :response clock outs)
                                       (cons 0 word)))))))
  :hints
  (("Goal"
    :use (fq468-layer-auth-response-step-uses-the-selected-ticket
          (:instance fq468-g50-layer-response-enqueues-the-model-word-of-its-request
            (a (fq468-auth-transfer-offset 'admit-seen n k
                 (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst)))
            (d (fq468-auth-transfer-offset 'dispatch-seen n k
                 (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst)) (fq468-outputs envs initst)))
            (bank (nth 0 bank-epoch)) (epoch-clocks (nth 1 bank-epoch)) (epoch-start (nth 2 bank-epoch))
            (fill-clocks (nth 3 bank-epoch)) (post-clocks (nth 4 bank-epoch)))
          (:instance fq468-g50-layer-request-pop-is-a-shared-auth-admission-with-its-address
            (k (fq468-after-clocks
                (fq468-auth-transfer-offset 'admit-seen n k (fq468-auth-transfer-count 'retire-seen n k (fq468-outputs envs initst))
                                           (fq468-outputs envs initst)) k))))
    :in-theory (e/d (fq468-layer-auth-response-step-window fq468-layer-authenticated-weight-return-window
                     fq468-auth-admission-ticket)
                    (fq468-outputs fq468-after-clocks fq468-auth-queue-control-pin
                     fq468-auth-transfer-count fq468-auth-transfer-offset fq468-auth-admission-tickets
                     fq468-model-auth-empty-anchor fq468-model-alignment-window fq468-model-aligned-occupancy
                     fq468-g50-owner-ring-ok fq468-auth-healthy-queue-clock fq468-layer-auth-response-clock
                     fq468-layer-auth-request-clock fq468-layer-q2-pin fq468-layer-q2-incoming fq468-layer-q2-outgoing
                     fq468-owner-pin fq468-model-arbiter-pin fq468-auth-request-write-pin
                     fq468-auth-request-history-clock fq468-auth-request-head-agrees fq468-auth-request-history-window
                     fq468-auth-response-history-clock fq468-auth-response-history-window
                     fq468-weight-complete-bank-epoch unsigned-byte-p nth))
    :do-not-induct t))
  :rule-classes nil)
