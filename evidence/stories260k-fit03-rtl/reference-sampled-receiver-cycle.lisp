(in-package "ACL2")
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-reading-the-updated-reference-field
  (equal (tp-get key (tp-set field value sampled))
         (if (equal key field) value (tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-sampler-clock-preserves-the-reference-receiver
  (equal (tp-get :rx (car (ts-sample-clock rom sampled))) (tp-get :rx sampled))
  :hints (("Goal"
           :in-theory (e/d (ts-sample-clock ts-update tp-reply s03-reading-the-updated-reference-field
                            car-cons cdr-cons)
                           (tp-get tp-set tp-read ts-row ts-cdf-cross-p ts-product-step
                            ts-advance ts-rotl ts-u64 tp-frame))
           :do-not-induct t))))

(local (defthmd s03-sampled-core-clock-preserves-the-reference-receiver
  (equal (tp-get :rx (car (ts-core-clock rom sampled))) (tp-get :rx sampled))
  :hints (("Goal"
           :in-theory (e/d (ts-core-clock ts-update ts-score ts-write-row
                            s03-reading-the-updated-reference-field car-cons cdr-cons)
                           (tp-get tp-set tp-transaction tp-decode tp-read tp-write tp-slot tp-count
                            tp-reads max ifix))
           :do-not-induct t))))

(local (defthmd s03-the-shared-idle-commands-preserve-the-reference-receiver
  (implies (not (tp-get :plan sampled))
    (equal (tp-get :rx (car (tp-dispatch rom packet edge sampled))) (tp-get :rx sampled)))
  :hints (("Goal"
           :in-theory (e/d (tp-dispatch tp-reply s03-reading-the-updated-reference-field car-cons cdr-cons)
                           (tp-get tp-set tp-kind tp-token tp-frame tp-plan tp-engine))
           :do-not-induct t))))

(local (defthmd s03-sampled-dispatch-preserves-the-reference-receiver-after-the-byte-clock
  (equal (tp-get :rx (car (ts-dispatch rom packet edge sampled))) (tp-get :rx sampled))
  :hints (("Goal"
           :in-theory (e/d (ts-dispatch ts-update tp-reply s03-reading-the-updated-reference-field
                            s03-the-shared-idle-commands-preserve-the-reference-receiver
                            s03-sampled-core-clock-preserves-the-reference-receiver
                            s03-sampler-clock-preserves-the-reference-receiver car-cons cdr-cons)
                           (tp-get tp-set tp-kind tp-token tp-frame tp-plan tp-dispatch
                            ts-core-plan ts-core-clock ts-sample-clock ts-initial ts-seed-bytes tp-crc))
           :do-not-induct t))))

(defthmd s03-every-released-reference-cycle-advances-the-receiver-from-the-binary-input-clock
  (implies (equal (car pins) 1)
    (equal (tp-get :rx (mv-nth 0 (ts-cycle pins edge rom sampled)))
           (tp-rx (cadr pins) (tp-get :rx sampled))))
  :hints (("Goal"
           :in-theory (e/d (ts-cycle ts-update s03-reading-the-updated-reference-field
                            s03-sampled-dispatch-preserves-the-reference-receiver-after-the-byte-clock
                            car-cons cdr-cons)
                           (tp-get tp-set tp-rx tp-tx-advance ts-parse ts-dispatch))
           :do-not-induct t)))
