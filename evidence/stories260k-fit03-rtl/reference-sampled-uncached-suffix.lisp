(in-package "ACL2")
(include-book "reference-sampled-step-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-tape-has-an-uncached-suffix-p (s)
  (let ((tape (tp-get :tape s)) (cached (nfix (tp-get :cached s))))
    (if (consp tape) (< cached (len tape)) (equal cached 0))))

(local (defthm s03-the-uncached-suffix-is-unaffected-by-an-unrelated-field-update
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-an-active-reference-core-clock-preserves-the-uncached-suffix
  (implies (s03-sampled-tape-has-an-uncached-suffix-p s)
    (s03-sampled-tape-has-an-uncached-suffix-p (mv-nth 0 (ts-core-clock rom s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-tape-has-an-uncached-suffix-p ts-core-clock ts-score ts-write-row ts-update)
                           (tp-get tp-set tp-write tp-transaction tp-decode tp-count))
           :do-not-induct t))))

(local (defthmd s03-the-reference-sampling-clock-preserves-the-uncached-suffix
  (implies (s03-sampled-tape-has-an-uncached-suffix-p s)
    (s03-sampled-tape-has-an-uncached-suffix-p (mv-nth 0 (ts-sample-clock rom s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-tape-has-an-uncached-suffix-p ts-sample-clock ts-write-row ts-update tp-reply
                            len-of-append)
                           (tp-get tp-set tp-frame tp-write ts-product-step ts-cdf-cross-p ts-row
                            mod ts-advance ts-u64 ts-rotl))
           :do-not-induct t))))

(local (defthmd s03-an-idle-reference-greedy-dispatch-preserves-the-uncached-suffix
  (implies (and (s03-sampled-tape-has-an-uncached-suffix-p s) (not (tp-get :plan s)))
    (s03-sampled-tape-has-an-uncached-suffix-p (mv-nth 0 (tp-dispatch rom packet edge s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-tape-has-an-uncached-suffix-p tp-dispatch tp-reply len-of-append)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan tp-engine))
           :do-not-induct t))))

(local (defthmd s03-every-sampled-reference-dispatch-preserves-the-uncached-suffix
  (implies (s03-sampled-tape-has-an-uncached-suffix-p s)
    (s03-sampled-tape-has-an-uncached-suffix-p (mv-nth 0 (ts-dispatch rom packet edge s))))
  :hints (("Goal"
           :use (s03-an-active-reference-core-clock-preserves-the-uncached-suffix
                 s03-the-reference-sampling-clock-preserves-the-uncached-suffix
                 (:instance s03-an-idle-reference-greedy-dispatch-preserves-the-uncached-suffix
                            (packet (if (eq packet :timeout) nil packet))))
           :in-theory (e/d (s03-sampled-tape-has-an-uncached-suffix-p ts-dispatch ts-update tp-reply)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan ts-core-plan
                            tp-dispatch ts-core-clock ts-sample-clock tp-crc ts-seed-bytes ts-initial))
           :do-not-induct t))))

(defthmd s03-every-reference-clock-preserves-an-uncached-suffix-on-nonempty-tapes
  (implies (s03-sampled-tape-has-an-uncached-suffix-p s)
    (s03-sampled-tape-has-an-uncached-suffix-p (mv-nth 0 (ts-cycle pins edge rom s))))
  :hints (("Goal"
           :use ((:instance s03-every-sampled-reference-dispatch-preserves-the-uncached-suffix
                            (packet (mv-nth 0 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                            (s (ts-update (list :partial
                                                  (mv-nth 1 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s)))
                                               :wait
                                                  (mv-nth 2 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                                          (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))
           :in-theory (e/d (s03-sampled-tape-has-an-uncached-suffix-p ts-cycle ts-reset tp-reset ts-update)
                           (tp-get tp-set ts-initial ts-parse ts-dispatch tp-tx-advance tp-rx tp-rx-reset))
           :do-not-induct t)))

(defthmd s03-a-sampled-reset-establishes-the-uncached-suffix-invariant
  (s03-sampled-tape-has-an-uncached-suffix-p (ts-reset))
  :hints (("Goal" :in-theory (enable s03-sampled-tape-has-an-uncached-suffix-p ts-reset ts-update tp-reset tp-get tp-set))))

