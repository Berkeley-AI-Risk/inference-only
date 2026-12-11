(in-package "ACL2")
(include-book "reference-sampled-scalar-contract"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (in-theory (disable tp-get tp-set tp-engine tp-transaction tp-decode tp-read tp-write tp-plan tp-position
                           tp-frame tp-kind tp-rx tp-tx-advance ts-advance ts-seed-bytes ts-initial ts-u64 ts-rotl
                           ts-cdf-cross-p ts-product-step ts-row ts-parse (tau-system))))

(defund s03-reference-vocabulary-state-p (s)
  (and (m5dp-token-list-p (tp-get :tape s))
       (implies (member-eq (tp-get :phase s) '(:read-mass :cross))
         (and (unsigned-byte-p 9 (tp-get :row s)) (unsigned-byte-p 9 (tp-get :selected s))))))

(local (defthm s03-a-reference-state-write-only-changes-the-selected-field
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s) :in-theory (enable tp-get tp-set)))))

(local (defthm s03-the-initial-empty-reference-has-no-tape-or-active-mass-scan
  (and (equal (tp-get :tape nil) nil) (equal (tp-get :phase nil) nil))
  :hints (("Goal" :in-theory (enable tp-get)))))

(local (defthmd s03-appending-a-defined-vocabulary-token-keeps-the-reference-tape-typed
  (implies (and (m5dp-token-list-p tape) (unsigned-byte-p 9 token))
    (m5dp-token-list-p (append tape (list token))))
  :hints (("Goal" :induct (m5dp-token-list-p tape) :in-theory (enable m5dp-token-list-p append)))))

(local (defthmd s03-advancing-the-mass-scan-row-keeps-its-nine-bit-index
  (unsigned-byte-p 9 (mod (1+ (nfix row)) 512))
  :hints (("Goal" :use ((:instance mod-bounds-1 (x (1+ (nfix row))) (y 512)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (mod))))))

(local (defthmd s03-reference-core-clocks-and-score-stores-preserve-vocabulary-state
  (implies (s03-reference-vocabulary-state-p s)
    (s03-reference-vocabulary-state-p (mv-nth 0 (ts-core-clock rom s))))
  :hints (("Goal" :in-theory (e/d (ts-core-clock ts-score ts-write-row ts-update s03-reference-vocabulary-state-p)
                                  (loghead nth m5dp-token-list-p))
           :do-not-induct t))))

(local (defthmd s03-reference-sampler-clocks-preserve-vocabulary-state
  (implies (s03-reference-vocabulary-state-p s)
    (s03-reference-vocabulary-state-p (mv-nth 0 (ts-sample-clock rom s))))
  :hints (("Goal"
           :use ((:instance s03-advancing-the-mass-scan-row-keeps-its-nine-bit-index (row (tp-get :row s)))
                 (:instance s03-appending-a-defined-vocabulary-token-keeps-the-reference-tape-typed
                            (tape (tp-get :tape s))
                            (token (if (ts-cdf-cross-p (nfix (tp-get :prefix s)) (ifix (tp-get :row-data s))
                                                       (nfix (tp-get :target s)))
                                       (nfix (tp-get :row s)) (nfix (tp-get :selected s))))))
           :in-theory (e/d (ts-sample-clock ts-update ts-write-row tp-reply s03-reference-vocabulary-state-p
                                            unsigned-byte-p integer-range-p)
                           (m5dp-token-list-p tp-get mod ts-rotl ts-u64))
           :do-not-induct t))))

(local (defthm s03-the-reference-command-argument-is-natural
  (natp (tp-token packet))
  :hints (("Goal" :in-theory (enable tp-token)))
  :rule-classes :type-prescription))

(local (defthmd s03-the-idle-ordinary-command-dispatch-preserves-the-token-tape-and-mass-scan-bounds
  (implies (and (s03-reference-vocabulary-state-p s) (not (tp-get :plan s)))
    (s03-reference-vocabulary-state-p (mv-nth 0 (tp-dispatch rom packet edge s))))
  :hints (("Goal"
           :use ((:instance s03-appending-a-defined-vocabulary-token-keeps-the-reference-tape-typed
                            (tape (tp-get :tape s)) (token (tp-token packet))))
           :in-theory (e/d (tp-dispatch tp-reply s03-reference-vocabulary-state-p unsigned-byte-p integer-range-p)
                           (m5dp-token-list-p tp-get tp-token tp-plan))
           :do-not-induct t))))

(local (defthmd s03-reference-dispatch-preserves-vocabulary-state
  (implies (s03-reference-vocabulary-state-p s)
    (s03-reference-vocabulary-state-p (mv-nth 0 (ts-dispatch rom packet edge s))))
  :hints (("Goal"
           :use (s03-reference-core-clocks-and-score-stores-preserve-vocabulary-state
                 s03-reference-sampler-clocks-preserve-vocabulary-state
                 s03-the-idle-ordinary-command-dispatch-preserves-the-token-tape-and-mass-scan-bounds)
           :in-theory (union-theories '(ts-dispatch tp-reply ts-update s03-reference-vocabulary-state-p
                                        s03-a-reference-state-write-only-changes-the-selected-field
                                        mv-nth-of-cons car-cons cdr-cons cons-equal member-equal
                                        (:e equal) (:e tp-get) (:e m5dp-token-list-p) (:e member-equal) (:e consp)
                                        (:e endp) (:e nth) (:e <) (:e not) (:e tp-token))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-reference-sampled-service-clock-preserves-vocabulary-state
  (implies (s03-reference-vocabulary-state-p s)
    (s03-reference-vocabulary-state-p (mv-nth 0 (ts-cycle pins edge rom s))))
  :hints (("Goal"
           :use ((:instance s03-reference-dispatch-preserves-vocabulary-state
                            (packet (mv-nth 0 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                            (s (ts-update (list :partial (mv-nth 1 (ts-parse (nth 6 (tp-get :rx s))
                                                                      (tp-get :partial s) (tp-get :wait s)))
                                                 :wait (mv-nth 2 (ts-parse (nth 6 (tp-get :rx s))
                                                                      (tp-get :partial s) (tp-get :wait s))))
                                  (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))
           :in-theory (e/d (ts-cycle ts-reset ts-update tp-reset s03-reference-vocabulary-state-p)
                           (ts-parse tp-rx ts-dispatch ts-initial tp-rx-reset m5dp-token-list-p)))))

(defun s03-sampled-reference-after-pins (pins edge rom s)
  (if (endp pins) s
    (mv-let (next events commit) (ts-cycle (car pins) edge rom s)
      (declare (ignore events commit))
      (s03-sampled-reference-after-pins (cdr pins) (1+ edge) rom next))))

(local (defthmd s03-reference-vocabulary-state-holds-through-arbitrary-pin-histories
  (implies (s03-reference-vocabulary-state-p s)
    (s03-reference-vocabulary-state-p (s03-sampled-reference-after-pins pins edge rom s)))
  :hints (("Goal" :induct (s03-sampled-reference-after-pins pins edge rom s)
           :in-theory (union-theories '(s03-sampled-reference-after-pins endp atom (:e consp))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-reference-sampled-service-clock-preserves-vocabulary-state (pins (car pins))))))))

(defthm stories260k-fit03-the-sampled-reference-tape-contains-only-vocabulary-tokens-after-any-pin-history
  (m5dp-token-list-p (tp-get :tape (s03-sampled-reference-after-pins pins edge rom (ts-reset))))
  :hints (("Goal" :use ((:instance s03-reference-vocabulary-state-holds-through-arbitrary-pin-histories (s (ts-reset))))
           :in-theory (union-theories '(s03-reference-vocabulary-state-p ts-reset ts-update tp-reset
                                        s03-a-reference-state-write-only-changes-the-selected-field
                                        (:e ts-initial) (:e tp-rx-reset) (:e tp-get) (:e m5dp-token-list-p)
                                        car-cons cdr-cons (:e consp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
