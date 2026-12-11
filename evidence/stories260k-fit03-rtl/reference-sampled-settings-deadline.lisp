(in-package "ACL2")
(include-book "reference-sampled-step-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-settings-deadline-p (s)
  (implies (equal (cadr (tp-get :partial s)) 3)
    (and (natp (tp-get :wait s)) (<= (tp-get :wait s) 9359))))

(local (defthm s03-a-deadline-field-update-keeps-other-reference-fields
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-parsing-a-reference-byte-keeps-the-settings-age-natural-and-bounded
  (mv-let (frame next next-age) (ts-parse byte partial age)
    (declare (ignore frame))
    (implies (and (implies (equal (cadr partial) 3) (and (natp age) (<= age 9359)))
                  (equal (cadr next) 3))
      (and (natp next-age) (<= next-age 9359))))
  :hints (("Goal" :in-theory (enable ts-parse) :do-not-induct t))))

(local (defthmd s03-the-core-preserves-the-reference-settings-deadline
  (implies (s03-reference-settings-deadline-p s)
    (s03-reference-settings-deadline-p (mv-nth 0 (ts-core-clock rom s))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-settings-deadline-p ts-core-clock ts-score ts-write-row ts-update)
                           (tp-get tp-set tp-write tp-transaction tp-decode tp-count))
           :do-not-induct t))))

(local (defthmd s03-the-sampler-preserves-the-reference-settings-deadline
  (implies (s03-reference-settings-deadline-p s)
    (s03-reference-settings-deadline-p (mv-nth 0 (ts-sample-clock rom s))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-settings-deadline-p ts-sample-clock ts-write-row ts-update tp-reply)
                           (tp-get tp-set tp-frame tp-write ts-product-step ts-cdf-cross-p ts-row
                            mod ts-advance ts-u64 ts-rotl))
           :do-not-induct t))))

(local (defthmd s03-an-idle-fallback-command-preserves-the-reference-settings-deadline
  (implies (and (s03-reference-settings-deadline-p s) (not (tp-get :plan s)))
    (s03-reference-settings-deadline-p (mv-nth 0 (tp-dispatch rom packet edge s))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-settings-deadline-p tp-dispatch tp-reply)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan tp-engine))
           :do-not-induct t))))

(local (defthmd s03-dispatch-preserves-the-reference-settings-deadline
  (implies (s03-reference-settings-deadline-p s)
    (s03-reference-settings-deadline-p (mv-nth 0 (ts-dispatch rom packet edge s))))
  :hints (("Goal"
           :use (s03-the-core-preserves-the-reference-settings-deadline
                 s03-the-sampler-preserves-the-reference-settings-deadline
                 (:instance s03-an-idle-fallback-command-preserves-the-reference-settings-deadline
                            (packet (if (eq packet :timeout) nil packet))))
           :in-theory (e/d (s03-reference-settings-deadline-p ts-dispatch ts-update tp-reply)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan ts-core-plan
                            tp-dispatch ts-core-clock ts-sample-clock tp-crc ts-seed-bytes ts-initial))
           :do-not-induct t))))

(defthmd s03-the-sampled-reference-reset-starts-with-a-valid-settings-deadline
  (s03-reference-settings-deadline-p (ts-reset))
  :hints (("Goal"
           :in-theory (enable s03-reference-settings-deadline-p ts-reset ts-update tp-reset tp-get tp-set))))

(defthmd s03-every-sampled-reference-clock-keeps-the-settings-deadline-in-range
  (implies (s03-reference-settings-deadline-p s)
    (s03-reference-settings-deadline-p (mv-nth 0 (ts-cycle pins edge rom s))))
  :hints (("Goal"
           :use ((:instance s03-parsing-a-reference-byte-keeps-the-settings-age-natural-and-bounded
                            (byte (nth 6 (tp-get :rx s))) (partial (tp-get :partial s)) (age (tp-get :wait s)))
                 (:instance s03-dispatch-preserves-the-reference-settings-deadline
                            (packet (mv-nth 0 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                            (s (ts-update (list :partial
                                                  (mv-nth 1 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s)))
                                               :wait
                                                  (mv-nth 2 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                                          (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))
           :in-theory (e/d (s03-reference-settings-deadline-p ts-cycle ts-reset tp-reset ts-update)
                           (tp-get tp-set ts-initial ts-parse ts-dispatch tp-tx-advance tp-rx tp-rx-reset))
           :do-not-induct t)))
