; The original scalar FETCH arguments and scalar retirement values.
(in-package "ACL2")

(include-book "reference-fitted-scalar-footprint" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-token-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-rms-gain" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-rotary" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-residual" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-swiglu" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-reset (:e tp-reset)
  m5d-reference-cache-shadows-through m5d-live-coordinate-p m5d-logical-cursor
  m5d-reference-cursor m5d-source-invariant m5d-inflight m5d-fitted-prefix-transaction
  tp-get tp-decode tp-transaction (tau-system))))

(defthmd m5d-every-fitted-prefix-transaction-fits-the-original-scalar-lanes
  (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                (m5dp-token-list-p tape))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-fitted-token-scalar-transactions-fit-the-reached-tape
          m5d-fitted-winner-scalar-transactions-fit
          m5d-fitted-rms-setup-scalar-transactions-fit m5d-fitted-rms-gain-scalar-transactions-fit
          m5d-fitted-projection-scalar-transactions-fit m5d-fitted-rotary-scalar-transactions-fit
          m5d-fitted-score-scale-scalar-transactions-fit m5d-fitted-attention-exp-scalar-transactions-fit
          m5d-fitted-residual-scalar-transactions-fit
          (:instance m5d-fitted-swiglu-scalar-transactions-fit (off (- pc 75)))
          (:instance m5d-nonscalar-fitted-instructions-satisfy-the-scalar-contract (rom (stories260k-fixed-rom))))
    :in-theory (e/d (member-equal) (signed-byte-p m5d-original-scalar-transaction-fits))
    :do-not-induct t)))

(defthmd m5d-every-reached-original-transaction-fits-the-scalar-lanes
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (m5d-original-scalar-transaction-fits (m5d-inflight rom ref))))
  :hints (("Goal"
    :use (m5dp-original-tape-from-reset-contains-only-9-bit-vocabulary-tokens
          m5d-original-reached-transaction-inherits-the-fitted-prefix-scalar-contract
          (:instance m5d-every-fitted-prefix-transaction-fits-the-original-scalar-lanes
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t)))

(defthmd m5d-every-selected-original-scalar-read-fits
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref))
         (width (m5d-original-scalar-width bank))
         (addr (list bank)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit))
                  width (assoc-equal addr (cadr (m5d-inflight rom ref))))
      (signed-byte-p width (tp-read addr (tp-get :ram ref) rom tape))))
  :hints (("Goal"
    :use (m5d-every-reached-original-transaction-fits-the-scalar-lanes
          (:instance m5d-checked-original-scalar-transaction-gives-the-selected-ram-width
            (decoded (tp-decode
                       (car (tp-get :plan (car (m5d-reference-cache-shadows-through history edge
                                                  (stories260k-fixed-rom) (tp-reset) nil nil))))
                       (nfix (tp-get :index (car (m5d-reference-cache-shadows-through history edge
                                                   (stories260k-fixed-rom) (tp-reset) nil nil))))))
            (rom (stories260k-fixed-rom))
            (ram (tp-get :ram (car (m5d-reference-cache-shadows-through history edge
                                      (stories260k-fixed-rom) (tp-reset) nil nil))))
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-inflight) (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthmd m5d-scalar-width-reset-agreement-is-symmetric
  (implies (m5d-agree dirty left right) (m5d-agree dirty right left))
  :hints (("Goal" :expand ((m5d-agree dirty right left))
    :use ((:instance m5d-agree-necc (a left) (b right) (key (m5d-agree-witness dirty right left))))))))

(local
 (defthmd m5d-scalar-width-source-starts-in-reset-agreement
  (m5d-reference-cache-history-state-p rom (tp-reset) nil nil)
  :hints (("Goal"
    :use ((:instance m5d-old-head-preserves-nonhead-cells (pos -1) (ram nil) (tape nil))
          (:instance m5d-scalar-width-reset-agreement-is-symmetric
            (dirty *m5d-head-writes*) (left (tp-run-plan (tp-head -1) nil rom nil)) (right nil)))
    :expand ((tp-plan 0 0))
    :in-theory (e/d (m5d-reference-cache-history-state-p m5d-source-invariant
                     m5d-idle-numerical-p m5d-full-ram tp-reset (:e tp-reset) tp-get)
                    (tp-head (:e tp-head) tp-run-plan m5d-agree tp-plan (:e tp-plan)))
    :do-not-induct t))))

(local
 (defthmd m5d-original-positive-age-retains-the-true-transaction-for-retirement
  (let ((ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
    (implies (and (tp-get :plan ref) (posp (tp-get :age ref)))
      (equal (tp-get :txn ref) (m5d-inflight rom ref))))
  :hints (("Goal"
    :use (m5d-scalar-width-source-starts-in-reset-agreement
          (:instance m5d-every-finite-original-pin-prefix-has-the-aligned-fresh-cache-shadow
            (reference (tp-reset)) (shadow nil) (dirty nil)))
    :in-theory (union-theories '(m5d-reference-cache-history-state-p m5d-source-invariant
       m5d-busy-numerical-p m5d-engine-valid zp nfix posp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd m5d-every-original-scalar-retirement-value-fits
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref))
         (tx (tp-get :txn ref))
         (width (m5d-original-scalar-width bank)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit))
                  (tp-get :plan ref) (posp (tp-get :age ref))
                  width (equal (nth 2 tx) (list bank)))
      (signed-byte-p width (nth 3 tx))))
  :hints (("Goal"
    :use (m5d-every-reached-original-transaction-fits-the-scalar-lanes
          (:instance m5d-original-positive-age-retains-the-true-transaction-for-retirement
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-value-fits)
                    (signed-byte-p))
    :do-not-induct t)))
