(in-package "ACL2")
(include-book "reference-sampled-clear-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-parser-normalizes-the-wait-word-before-using-it
  (equal (ts-parse byte partial (nfix wait)) (ts-parse byte partial wait))
  :hints (("Goal" :in-theory (enable ts-parse)))))

(local (defthmd s03-replacing-a-present-field-commutes-with-updating-a-distinct-field
  (implies (and (not (equal key other)) (assoc-equal key s))
    (equal (tp-set key value (tp-set other x s))
           (tp-set other x (tp-set key value s))))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-updating-a-distinct-field-preserves-the-old-field-and-its-presence
  (implies (not (equal key other))
    (equal (assoc-equal key (tp-set other x s)) (assoc-equal key s)))
  :hints (("Goal" :induct (put-assoc-equal other x s)
           :in-theory (enable tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-setting-the-same-reference-field-twice-keeps-the-second-value
  (equal (tp-set field value (tp-set field old s)) (tp-set field value s))
  :hints (("Goal" :induct (put-assoc-equal field old s)
           :in-theory (enable tp-set put-assoc-equal)))))

(local (defthmd s03-a-same-field-lookup-returns-the-just-written-pair
  (equal (assoc-equal field (tp-set field value s)) (cons field value))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-setting-present-receiver-and-parser-fields-commutes-with-a-wait-update
  (implies (and (assoc-equal :rx s) (assoc-equal :partial s))
    (equal (tp-set :rx rx (tp-set :partial partial (tp-set :wait wait s)))
           (tp-set :wait wait (tp-set :rx rx (tp-set :partial partial s)))))
  :hints (("Goal"
           :use ((:instance s03-replacing-a-present-field-commutes-with-updating-a-distinct-field
                            (key :partial) (other :wait) (value partial) (x wait))
                 (:instance s03-replacing-a-present-field-commutes-with-updating-a-distinct-field
                            (key :rx) (other :wait) (value rx) (x wait) (s (tp-set :partial partial s))))
           :in-theory (union-theories '(s03-updating-a-distinct-field-preserves-the-old-field-and-its-presence)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-normalizing-the-reference-wait-word-preserves-the-cycle-and-only-normalizes-a-reply-successor
  (let* ((wait (tp-get :wait s))
         (actual (ts-cycle pins edge rom s))
         (normalized (ts-cycle pins edge rom (tp-set :wait (nfix wait) s))))
    (implies (and (assoc-equal :rx s) (assoc-equal :partial s))
      (equal normalized
             (if (and (eql (car pins) 1) (tp-get :tx s))
                 (mv (tp-set :wait (nfix wait) (mv-nth 0 actual)) (mv-nth 1 actual) (mv-nth 2 actual))
               actual))))
  :hints (("Goal"
           :use ((:instance s03-replacing-a-present-field-commutes-with-updating-a-distinct-field
                            (key :tx) (other :wait) (value (tp-tx-advance (tp-get :tx s)))
                            (x (nfix (tp-get :wait s))) (s (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s))))
           :in-theory (e/d (ts-cycle ts-update tp-get
                            s03-the-parser-normalizes-the-wait-word-before-using-it
                            s03-replacing-a-present-field-commutes-with-updating-a-distinct-field
                            s03-updating-a-distinct-field-preserves-the-old-field-and-its-presence
                            s03-setting-present-receiver-and-parser-fields-commutes-with-a-wait-update
                            s03-a-same-field-lookup-returns-the-just-written-pair
                            s03-setting-the-same-reference-field-twice-keeps-the-second-value)
                           (nfix tp-set tp-rx tp-tx-advance ts-parse ts-dispatch ts-reset))
           :do-not-induct t)))
