(in-package "ACL2")
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-reference-sends-only-while-parked-p (reference)
  (implies (tp-get :tx reference)
    (and (not (tp-get :plan reference)) (not (tp-get :phase reference))
         (not (tp-get :partial reference)))))

(local (defthmd s03-a-transmit-mode-field-update-leaves-the-unrelated-reference-fields
  (equal (tp-get field (tp-set key value reference))
         (if (equal field key) value (tp-get field reference)))
  :hints (("Goal" :induct (put-assoc-equal key value reference)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-a-reference-core-step-leaves-the-transmit-field-unchanged
  (equal (tp-get :tx (mv-nth 0 (ts-core-clock rom reference))) (tp-get :tx reference))
  :hints (("Goal"
           :in-theory (e/d (ts-core-clock ts-score ts-write-row ts-update
                            s03-a-transmit-mode-field-update-leaves-the-unrelated-reference-fields)
                           (tp-get tp-set tp-write tp-transaction tp-decode tp-count))
           :do-not-induct t))))

(local (defthmd s03-a-reference-sampler-reply-cancels-its-active-phase
  (implies (and (not (tp-get :tx reference)) (not (tp-get :plan reference)))
    (s03-reference-sends-only-while-parked-p (mv-nth 0 (ts-sample-clock rom reference))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-sends-only-while-parked-p ts-sample-clock ts-write-row
                            ts-update tp-reply s03-a-transmit-mode-field-update-leaves-the-unrelated-reference-fields)
                           (tp-get tp-set tp-frame tp-write ts-product-step ts-cdf-cross-p ts-row
                            mod ts-advance ts-u64 ts-rotl))
           :do-not-induct t))))

(local (defthmd s03-a-reference-idle-fallback-reply-leaves-the-service-parked
  (implies (and (not (tp-get :tx reference))
                (not (tp-get :plan reference)) (not (tp-get :phase reference)))
    (s03-reference-sends-only-while-parked-p (mv-nth 0 (tp-dispatch rom packet edge reference))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-sends-only-while-parked-p tp-dispatch tp-reply
                            s03-a-transmit-mode-field-update-leaves-the-unrelated-reference-fields)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan tp-engine))
           :do-not-induct t))))

(local (defthmd s03-dispatch-starts-a-reference-reply-only-after-parking-the-service
  (implies (not (tp-get :tx reference))
    (s03-reference-sends-only-while-parked-p (mv-nth 0 (ts-dispatch rom packet edge reference))))
  :hints (("Goal"
           :use (s03-a-reference-core-step-leaves-the-transmit-field-unchanged
                 s03-a-reference-sampler-reply-cancels-its-active-phase
                 (:instance s03-a-reference-idle-fallback-reply-leaves-the-service-parked
                            (packet (if (eq packet :timeout) nil packet))))
           :in-theory (e/d (s03-reference-sends-only-while-parked-p ts-dispatch ts-update tp-reply
                            s03-a-transmit-mode-field-update-leaves-the-unrelated-reference-fields)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan ts-core-plan
                            tp-dispatch ts-core-clock ts-sample-clock tp-crc ts-seed-bytes ts-initial))
           :do-not-induct t))))

(defthmd s03-reference-reset-starts-with-a-parked-transmitter
  (s03-reference-sends-only-while-parked-p (ts-reset))
  :hints (("Goal" :in-theory (enable s03-reference-sends-only-while-parked-p ts-reset ts-update tp-reset tp-get tp-set))))

(defthmd s03-a-reference-service-clock-preserves-parked-mode-whenever-it-drives-a-reply
  (implies (s03-reference-sends-only-while-parked-p reference)
    (s03-reference-sends-only-while-parked-p (mv-nth 0 (ts-cycle pins edge rom reference))))
  :hints (("Goal"
           :use (s03-reference-reset-starts-with-a-parked-transmitter
                 (:instance s03-dispatch-starts-a-reference-reply-only-after-parking-the-service
                            (packet (mv-nth 0 (ts-parse (nth 6 (tp-get :rx reference))
                                                       (tp-get :partial reference) (tp-get :wait reference))))
                            (reference
                             (ts-update (list :partial (mv-nth 1 (ts-parse (nth 6 (tp-get :rx reference))
                                                                          (tp-get :partial reference) (tp-get :wait reference)))
                                              :wait (mv-nth 2 (ts-parse (nth 6 (tp-get :rx reference))
                                                                       (tp-get :partial reference) (tp-get :wait reference))))
                                        (tp-set :rx (tp-rx (cadr pins) (tp-get :rx reference)) reference)))))
           :in-theory (e/d (s03-reference-sends-only-while-parked-p ts-cycle ts-update
                            s03-a-transmit-mode-field-update-leaves-the-unrelated-reference-fields)
                           (tp-get tp-set ts-reset ts-initial ts-parse ts-dispatch tp-tx-advance tp-rx tp-rx-reset))
           :do-not-induct t)))
