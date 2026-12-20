(in-package "SV")

(include-book "embedding-tied-metadata-route"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-tied-metadata-reader-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-reader-request-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-owned-metadata"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-tied-metadata-route-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-tied-metadata-route-fsm-output-map))) (nth k outs)))

(defund fq468-tied-metadata-request-sample (group index k envs outs)
  (and (unsigned-byte-p 6 group) (< group 63) (unsigned-byte-p 3 index)
       (fq468-tied-metadata-reset-released k envs outs)
       (fq468-tied-metadata-live-sample 1 k outs)
       (equal (fq468-tied-metadata-pin 'base-seen k outs) (+ 213744 (* 8 group)))
       (equal (fq468-tied-metadata-pin 'word-index-seen k outs) index)
       (unsigned-byte-p 1 (fq468-tied-metadata-pin 'ready-seen k outs))
       (fq468-clock (fq468-tied-metadata-route-fsm-constraints) k envs outs)
       (equal (fq468-tied-metadata-route-pin 'phase-seen k outs) 2)
       (equal (fq468-tied-metadata-route-pin 'owner-seen k outs) 1)
       (unsigned-byte-p 1 (fq468-tied-metadata-route-pin 'outer-ready-seen k outs))))

(local (defthm fq468-metadata-request-first-sample-has-no-overrides
  (implies (and (natp k)
                (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-tied-metadata-index-address-bounds
  (implies (and (unsigned-byte-p 6 group) (< group 63) (unsigned-byte-p 3 index))
           (and (unsigned-byte-p 19 (+ 213744 (* 8 group)))
                (unsigned-byte-p 18 (+ 213744 (* 8 group) index))
                (<= 213744 (+ 213744 (* 8 group) index))
                (< (+ 213744 (* 8 group) index) 214248)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))
  :rule-classes nil))

(local (defthm fq468-tied-metadata-child-offer-addresses-its-group-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-tied-metadata-request-sample group index k envs outs)
             (and (equal (fq468-tied-metadata-pin 'request k outs) 1)
                  (equal (fq468-tied-metadata-pin 'address k outs)
                         (+ 213744 (* 8 group) index)))))
  :hints (("Goal"
           :use (fq468-tied-metadata-index-address-bounds
                 (:instance fq468-g50-tied-metadata-request-addresses-the-registered-word-index (base-cycle k))
                 fq468-metadata-request-first-sample-has-no-overrides)
           :in-theory (e/d (fq468-tied-metadata-request-sample fq468-tied-metadata-reset-released
                            fq468-tied-metadata-live-sample fq468-tied-metadata-pin fq468-outputs fq468-clock
                            fq468-tied-metadata-reader-fsm-output-map unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-tied-metadata-route-pin))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tied-metadata-offer-selects-the-same-address-at-the-shell
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-tied-metadata-request-sample group index k envs outs)
             (and (equal (fq468-embedding-memory-pin 'req-valid-seen k outs) 1)
                  (equal (fq468-embedding-memory-pin 'req-address-seen k outs)
                         (+ 213744 (* 8 group) index)))))
  :hints (("Goal"
           :use (fq468-tied-metadata-child-offer-addresses-its-group-word fq468-tied-metadata-index-address-bounds
                 fq468-g50-metadata-route-probes-share-the-child-and-shell-pins
                 (:instance fq468-g50-metadata-owner-routes-its-child-request-and-ready (base-cycle k))
                 fq468-metadata-request-first-sample-has-no-overrides)
           :in-theory (e/d (fq468-tied-metadata-request-sample fq468-tied-metadata-route-pin fq468-tied-metadata-pin
                            fq468-embedding-memory-pin fq468-outputs fq468-clock
                            fq468-tied-metadata-route-fsm-output-map fq468-tied-metadata-reader-fsm-output-map
                            fq468-embedding-memory-edge-fsm-output-map unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            acl2::take-of-1 lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-tied-metadata-reset-released fq468-tied-metadata-live-sample))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-tied-metadata-capture-and-service-observe-their-physical-payloads
  (and (equal (fq468-tied-metadata-pin 'word-seen k outs) (fq468-embedding-memory-pin 'reader-data k outs))
       (equal (fq468-metadata-route-pin 'response-data k outs) (fq468-model-service-pin 'response-data k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-tied-metadata-pin fq468-embedding-memory-pin
                            fq468-metadata-route-pin fq468-model-service-pin
                            fq468-tied-metadata-reader-fsm-output-map fq468-embedding-memory-edge-fsm-output-map
                            fq468-auth-metadata-edge-fsm-output-map fq468-auth-service-edge-fsm-output-map)
                           (lhs-eval-zx nth))))))

(defund fq468-tied-metadata-response-capture (k request-clocks dispatch-clocks stalls fifo-clocks)
  (let* ((admit (fq468-after-clocks request-clocks (+ 2 k)))
         (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admit)))
         (retire (fq468-after-clocks stalls (+ 2 dispatch))))
    (fq468-after-clocks fifo-clocks (+ 2 retire))))

(defund fq468-tied-metadata-owned-transaction-window
  (group index k request-clocks dispatch-clocks stalls fifo-clocks owner-clocks envs outs)
  (let* ((admit (fq468-after-clocks request-clocks (+ 2 k)))
         (dispatch (fq468-after-clocks dispatch-clocks (+ 2 admit)))
         (retire (fq468-after-clocks stalls (+ 2 dispatch)))
         (accept (fq468-tied-metadata-response-capture k request-clocks dispatch-clocks stalls fifo-clocks)))
    (and (fq468-tied-metadata-request-sample group index k envs outs)
         (fq468-embedding-reader-request-clock k envs outs)
         (fq468-q2-admitted-record-retires :request request-clocks k envs outs)
         (fq468-shell-service-request-clock admit envs outs)
         (fq468-auth-admission-to-dispatch-window dispatch-clocks admit envs outs)
         (fq468-auth-rom-request dispatch envs outs)
         (fq468-metadata-latch-clock dispatch envs outs)
         (fq468-auth-dispatch-to-response-head-window stalls dispatch envs outs)
         (fq468-metadata-stall-window stalls (+ 2 dispatch) envs outs)
         (fq468-metadata-retirement-is-ready retire envs outs)
         (fq468-owner-request-reaches-response-head owner-clocks admit envs outs)
         (equal (fq468-after-clocks owner-clocks (+ 2 admit)) retire)
         (fq468-shell-service-response-clock retire envs outs)
         (fq468-q2-admitted-record-retires :response fifo-clocks retire envs outs)
         (fq468-embedding-reader-reply-clock accept envs outs)
         (fq468-tied-metadata-capture-clock accept envs outs))))

(defthm fq468-g50-tied-metadata-request-delivers-its-pinned-word-to-the-child-capture
  (let* ((outs (fq468-outputs envs initst))
         (accept (fq468-tied-metadata-response-capture k request-clocks dispatch-clocks stalls fifo-clocks))
         (word (nth (+ (* 8 group) index) *fq468-pinned-embedding-metadata-words*)))
    (implies (fq468-tied-metadata-owned-transaction-window
              group index k request-clocks dispatch-clocks stalls fifo-clocks owner-clocks envs outs)
             (and (equal (fq468-tied-metadata-pin 'word-seen accept outs) word)
                  (equal (fq468-tied-metadata-pin 'saved-seen (+ 2 accept) outs) word))))
  :hints (("Goal"
           :use (fq468-g50-tied-metadata-offer-selects-the-same-address-at-the-shell
                 fq468-tied-metadata-index-address-bounds
                 (:instance fq468-g50-tracked-embedding-request-reaches-the-model-service-with-its-address
                   (n request-clocks))
                 (:instance fq468-g50-admitted-embedding-header-reaches-its-own-tagged-service-response
                   (k (fq468-after-clocks request-clocks (+ 2 k))) (n dispatch-clocks))
                 (:instance fq468-g50-model-service-reply-reaches-the-embedding-reader-through-the-shell
                   (k (fq468-after-clocks request-clocks (+ 2 k))))
                 (:instance fq468-g50-tied-metadata-capture-clock-installs-its-response
                   (k (fq468-after-clocks fifo-clocks
                        (+ 2 (fq468-after-clocks stalls
                               (+ 2 (fq468-after-clocks dispatch-clocks
                                      (+ 2 (fq468-after-clocks request-clocks (+ 2 k)))))))))))
           :in-theory (e/d (fq468-tied-metadata-owned-transaction-window fq468-tied-metadata-response-capture
                            fq468-tied-metadata-request-sample fq468-shell-service-response-clock)
                           (fq468-outputs fq468-after-clocks fq468-tied-metadata-reset-released
                            fq468-tied-metadata-live-sample fq468-tied-metadata-route-pin
                            fq468-clock fq468-tied-metadata-pin fq468-metadata-route-pin fq468-embedding-memory-pin
                            fq468-model-service-pin fq468-model-arbiter-pin fq468-auth-request-write-pin
                            fq468-auth-queue-control-pin fq468-q2-pin fq468-tied-metadata-capture-clock
                            fq468-embedding-reader-request-clock fq468-embedding-reader-reply-clock
                            fq468-q2-admitted-record-retires fq468-shell-service-request-clock
                            fq468-auth-admission-to-dispatch-window fq468-auth-rom-request fq468-metadata-latch-clock
                            fq468-auth-dispatch-to-response-head-window fq468-metadata-stall-window
                            fq468-metadata-retirement-is-ready fq468-owner-request-reaches-response-head
                            unsigned-byte-p nth))
           :do-not-induct t))
  :rule-classes nil)
