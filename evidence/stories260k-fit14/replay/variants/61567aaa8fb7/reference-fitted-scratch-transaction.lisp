; Source-level scratch width obligations on exact original transactions.
(in-package "ACL2")

(include-book "reference-fitted-scratch-footprint" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun m5d-scratch-arguments-fit (bank args)
  (or (endp args)
      (and (implies (equal (caaar args) bank)
                    (m5d-scratch-value-fits bank (cadar args)))
           (m5d-scratch-arguments-fit bank (cdr args)))))

(defund m5d-scratch-write-fits (tx)
  (m5d-scratch-value-fits (car (nth 2 tx)) (nth 3 tx)))

(local
 (defthm m5d-scratch-get-fit-of-named-argument
  (implies (and (m5d-scratch-arguments-fit (car addr) args)
                (assoc-equal addr args))
    (m5d-scratch-value-fits (car addr) (cadr (assoc-equal addr args))))
  :hints (("Goal" :induct (m5d-scratch-arguments-fit (car addr) args)))))

(local
 (defthmd m5d-scratch-args-look-up-the-original-value
  (implies (and (consp addr) (assoc-equal addr (tp-args args env ram rom tape)))
    (equal (cadr (assoc-equal addr (tp-args args env ram rom tape)))
           (tp-read addr ram rom tape)))
  :hints (("Goal" :induct (tp-args args env ram rom tape)
    :in-theory (e/d (tp-args assoc-equal) (tp-read tp-address tp-index))))))

(local
 (defthm m5d-scratch-lookup-of-extended-arguments
  (implies (consp key)
    (equal (assoc-equal key (append args extra))
           (or (assoc-equal key args) (assoc-equal key extra))))
  :hints (("Goal" :induct (append args extra)))))

(defthmd m5d-selected-scratch-transaction-argument-is-the-original-read
  (let* ((tx (tp-transaction decoded ram rom tape))
         (arg (assoc-equal addr (cadr tx))))
    (implies (and (consp addr) (m5d-scratch-type (car addr)) arg)
      (equal (cadr arg) (tp-read addr ram rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-scratch-args-look-up-the-original-value
            (args (cddar decoded)) (env (cadr decoded))))
    :in-theory (e/d (tp-transaction m5d-scratch-type)
                     (tp-decode tp-args tp-address tp-read tp-value (tau-system)))
    :do-not-induct t)))

(defthmd m5d-scratch-bound-on-transaction-arguments-gives-an-original-ram-bound
  (let* ((tx (tp-transaction decoded ram rom tape))
         (bank (car addr)))
    (implies (and (consp addr) (m5d-scratch-type bank) (assoc-equal addr (cadr tx))
                  (m5d-scratch-arguments-fit bank (cadr tx)))
      (m5d-scratch-value-fits bank (tp-read addr ram rom tape))))
  :hints (("Goal"
    :use (m5d-selected-scratch-transaction-argument-is-the-original-read
          (:instance m5d-scratch-get-fit-of-named-argument
            (args (cadr (tp-transaction decoded ram rom tape)))))
    :in-theory (disable m5d-scratch-value-fits tp-transaction tp-read)
    :do-not-induct t)))

(defund m5d-original-scratch-site-p (pc age i j k ell pos limit ref)
  (and (m5d-live-coordinate-p pc age i j k ell pos limit)
       (equal (m5d-reference-cursor ref)
              (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
       (equal (len (tp-get :tape ref)) (1+ limit))))

(defthmd m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
  (let* ((ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref)))
    (implies (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
      (equal (m5d-inflight rom ref)
             (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))))
  :hints (("Goal"
    :use (m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix)
    :in-theory (union-theories '(m5d-original-scratch-site-p m5d-fitted-prefix-transaction)
                               (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd m5d-reached-scratch-read-inherits-its-fitted-prefix-value-bound
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (bank (car addr)))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (consp addr) (m5d-scratch-type bank)
                  (assoc-equal addr (cadr (m5d-inflight rom ref)))
                  (m5d-scratch-arguments-fit bank (cadr tx)))
      (m5d-scratch-value-fits bank (tp-read addr (tp-get :ram ref) rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
            (rom (stories260k-fixed-rom)))
          (:instance m5d-scratch-bound-on-transaction-arguments-gives-an-original-ram-bound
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

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-reset (:e tp-reset) tp-get tp-decode tp-transaction m5d-reference-cache-shadows-through
  m5d-inflight m5d-source-invariant (tau-system))))

(local
 (defthmd m5d-scratch-width-reset-agreement-is-symmetric
  (implies (m5d-agree dirty left right) (m5d-agree dirty right left))
  :hints (("Goal" :expand ((m5d-agree dirty right left))
    :use ((:instance m5d-agree-necc (a left) (b right) (key (m5d-agree-witness dirty right left))))))))

(local
 (defthmd m5d-scratch-width-source-starts-in-reset-agreement
  (m5d-reference-cache-history-state-p rom (tp-reset) nil nil)
  :hints (("Goal"
    :use ((:instance m5d-old-head-preserves-nonhead-cells (pos -1) (ram nil) (tape nil))
          (:instance m5d-scratch-width-reset-agreement-is-symmetric
            (dirty *m5d-head-writes*) (left (tp-run-plan (tp-head -1) nil rom nil)) (right nil)))
    :expand ((tp-plan 0 0))
    :in-theory (e/d (m5d-reference-cache-history-state-p m5d-source-invariant
                     m5d-idle-numerical-p m5d-full-ram tp-reset (:e tp-reset) tp-get)
                    (tp-head (:e tp-head) tp-run-plan m5d-agree tp-plan (:e tp-plan)))
    :do-not-induct t))))

(defthmd m5d-original-positive-age-retains-the-scratch-retirement-transaction
  (let ((ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
    (implies (and (tp-get :plan ref) (posp (tp-get :age ref)))
      (equal (tp-get :txn ref) (m5d-inflight rom ref))))
  :hints (("Goal"
    :use (m5d-scratch-width-source-starts-in-reset-agreement
          (:instance m5d-every-finite-original-pin-prefix-has-the-aligned-fresh-cache-shadow
            (reference (tp-reset)) (shadow nil) (dirty nil)))
    :in-theory (union-theories '(m5d-reference-cache-history-state-p m5d-source-invariant
       m5d-busy-numerical-p m5d-engine-valid zp nfix posp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd m5d-reached-scratch-write-inherits-its-fitted-prefix-value-bound
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom (tp-get :tape ref))))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (tp-get :plan ref) (posp (tp-get :age ref))
                  (m5d-scratch-write-fits tx))
      (m5d-scratch-write-fits (tp-get :txn ref))))
  :hints (("Goal"
    :use ((:instance m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
             (rom (stories260k-fixed-rom)))
          (:instance m5d-original-positive-age-retains-the-scratch-retirement-transaction
             (rom (stories260k-fixed-rom))))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t)))
