(in-package "ACL2")
(include-book "reference-sampled-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-tape-capacity-p (s)
  (let ((length (len (tp-get :tape s)))
        (cached (nfix (tp-get :cached s))))
    (and (<= length (1+ *tp-context*))
         (<= cached *tp-context*)
         (<= cached length)
         (implies (or (tp-get :plan s) (tp-get :phase s))
           (<= length *tp-context*)))))

(local (defthm s03-tape-capacity-independent-state-fields
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s) :in-theory (enable tp-get tp-set)))))

(local (defthmd s03-the-reference-core-clock-keeps-the-tape-capacity
  (implies (and (s03-sampled-tape-capacity-p s) (tp-get :plan s))
    (s03-sampled-tape-capacity-p (mv-nth 0 (ts-core-clock rom s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-tape-capacity-p ts-core-clock ts-score ts-write-row ts-update)
                           (tp-get tp-set tp-write tp-transaction tp-decode tp-count))
           :do-not-induct t))))

(local (defthmd s03-the-last-reference-sampling-clock-may-append-past-the-context-limit
  (implies (and (s03-sampled-tape-capacity-p s) (not (tp-get :plan s)) (tp-get :phase s))
    (s03-sampled-tape-capacity-p (mv-nth 0 (ts-sample-clock rom s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-tape-capacity-p ts-sample-clock ts-write-row ts-update tp-reply
                            len-of-append)
                           (tp-get tp-set tp-frame tp-write ts-product-step ts-cdf-cross-p ts-row
                            mod ts-advance ts-u64 ts-rotl))
           :do-not-induct t))))

(local (defthmd s03-idle-reference-ordinary-commands-respect-the-context-limit
  (implies (and (s03-sampled-tape-capacity-p s) (not (tp-get :plan s)) (not (tp-get :phase s)))
    (s03-sampled-tape-capacity-p (mv-nth 0 (tp-dispatch rom packet edge s))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-tape-capacity-p tp-dispatch tp-reply len-of-append)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan tp-engine))
           :do-not-induct t))))

(local (defthmd s03-the-sampled-dispatch-preserves-capacity-on-every-command-and-active-clock
  (implies (s03-sampled-tape-capacity-p s)
    (s03-sampled-tape-capacity-p (mv-nth 0 (ts-dispatch rom packet edge s))))
  :hints (("Goal"
           :use (s03-the-reference-core-clock-keeps-the-tape-capacity
                 s03-the-last-reference-sampling-clock-may-append-past-the-context-limit
                 (:instance s03-idle-reference-ordinary-commands-respect-the-context-limit
                            (packet (if (eq packet :timeout) nil packet))))
           :in-theory (e/d (s03-sampled-tape-capacity-p ts-dispatch ts-update tp-reply)
                           (tp-get tp-set tp-frame tp-kind tp-token tp-plan ts-core-plan
                            tp-dispatch ts-core-clock ts-sample-clock tp-crc ts-seed-bytes ts-initial))
           :do-not-induct t))))

(local (defthmd s03-a-sampled-reference-board-clock-preserves-the-finite-tape-capacity
  (implies (s03-sampled-tape-capacity-p s)
    (s03-sampled-tape-capacity-p (mv-nth 0 (ts-cycle pins edge rom s))))
  :hints (("Goal"
           :use ((:instance s03-the-sampled-dispatch-preserves-capacity-on-every-command-and-active-clock
                            (packet (mv-nth 0 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                            (s (ts-update (list :partial
                                                   (mv-nth 1 (ts-parse (nth 6 (tp-get :rx s))
                                                                      (tp-get :partial s) (tp-get :wait s)))
                                                :wait (mv-nth 2 (ts-parse (nth 6 (tp-get :rx s))
                                                                        (tp-get :partial s) (tp-get :wait s))))
                                          (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))
           :in-theory (e/d (s03-sampled-tape-capacity-p ts-cycle ts-reset tp-reset ts-update)
                           (tp-get tp-set ts-initial ts-parse ts-dispatch tp-tx-advance tp-rx tp-rx-reset))
           :do-not-induct t))))

(defthm stories260k-fit03-every-sampled-reference-pin-history-respects-the-tape-and-cache-capacities
  (implies (s03-sampled-tape-capacity-p s)
    (s03-sampled-tape-capacity-p (s03-sampled-reference-after-pins pins edge rom s)))
  :hints (("Goal"
           :induct (s03-sampled-reference-after-pins pins edge rom s)
           :in-theory (union-theories '(s03-sampled-reference-after-pins endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-sampled-reference-board-clock-preserves-the-finite-tape-capacity
                            (pins (car pins))))))
  :rule-classes nil)

(defthmd s03-the-sampled-reference-reset-has-an-empty-tape-and-cache
  (s03-sampled-tape-capacity-p (ts-reset))
  :hints (("Goal" :in-theory (enable ts-reset s03-sampled-tape-capacity-p ts-update tp-reset tp-get tp-set))))
