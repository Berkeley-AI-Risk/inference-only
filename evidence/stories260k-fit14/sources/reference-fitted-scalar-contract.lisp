; Scalar widths of the original program, checked against the fitted observer
; catalog by native-reached-scalar-widths.
(in-package "ACL2")

(include-book "reference-fitted-scalar-fetch-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "scalar-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *m5d-original-scalar-widths*
  '((:token . 10) (:ss . 48) (:den . 48) (:a . 64) (:b . 64)
    (:c . 64) (:e . 32) (:best . 48) (:winner . 10)))

(defund m5d-original-scalar-width (bank)
  (cdr (assoc-eq bank *m5d-original-scalar-widths*)))

(defund m5d-original-scalar-value-fits (addr value)
  (let ((width (and (consp addr) (null (cdr addr))
                    (m5d-original-scalar-width (car addr)))))
    (or (not width) (signed-byte-p width value))))

(defun m5d-original-scalar-arguments-fit (args)
  (or (endp args)
      (and (m5d-original-scalar-value-fits (caar args) (cadar args))
           (m5d-original-scalar-arguments-fit (cdr args)))))

(defund m5d-original-scalar-transaction-fits (tx)
  (and (m5d-original-scalar-arguments-fit (cadr tx))
       (m5d-original-scalar-value-fits (nth 2 tx) (nth 3 tx))))

(defund m5d-fitted-prefix-transaction (pc i j k ell pos rom tape)
  (let* ((index (m5d-pc-index pc ell pos i j k))
         (ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
    (tp-transaction (tp-decode (m5d-source-block pc ell pos) index) ram rom tape)))

(local
 (defthm m5d-argument-fit-implies-fit-of-the-selected-value
  (implies (and (m5d-original-scalar-arguments-fit args) (assoc-equal addr args))
    (m5d-original-scalar-value-fits addr (cadr (assoc-equal addr args))))
  :hints (("Goal" :induct (m5d-original-scalar-arguments-fit args)))))

(local
 (defthmd m5d-scalar-arg-value-is-the-original-read
  (implies (and (consp addr)
                (assoc-equal addr (tp-args args env ram rom tape)))
    (equal (cadr (assoc-equal addr (tp-args args env ram rom tape)))
           (tp-read addr ram rom tape)))
  :hints (("Goal" :induct (tp-args args env ram rom tape)
            :in-theory (e/d (tp-args assoc-equal) (tp-read tp-address tp-index))))))

(local
 (defthm m5d-assoc-equal-of-extended-arguments
  (implies (consp key)
    (equal (assoc-equal key (append args extra))
           (or (assoc-equal key args) (assoc-equal key extra))))
  :hints (("Goal" :induct (append args extra)))))

(defthmd m5d-original-transaction-scalar-argument-is-the-ram-read
  (let* ((tx (tp-transaction decoded ram rom tape))
         (arg (assoc-equal (list bank) (cadr tx))))
    (implies (and (m5d-original-scalar-width bank) arg)
      (equal (cadr arg) (tp-read (list bank) ram rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-scalar-arg-value-is-the-original-read
            (addr (list bank)) (args (cddar decoded)) (env (cadr decoded))))
    :in-theory (e/d (tp-transaction m5d-original-scalar-width)
                     (tp-decode tp-args tp-address tp-read tp-value (tau-system)))
    :do-not-induct t)))

(defthmd m5d-checked-original-scalar-transaction-gives-the-selected-ram-width
  (let* ((tx (tp-transaction decoded ram rom tape))
         (addr (list bank))
         (width (m5d-original-scalar-width bank)))
    (implies (and width (assoc-equal addr (cadr tx))
                  (m5d-original-scalar-transaction-fits tx))
      (signed-byte-p width (tp-read addr ram rom tape))))
  :hints (("Goal"
    :use (m5d-original-transaction-scalar-argument-is-the-ram-read
          (:instance m5d-argument-fit-implies-fit-of-the-selected-value
            (addr (list bank)) (args (cadr (tp-transaction decoded ram rom tape)))))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-value-fits)
                    (tp-transaction tp-read signed-byte-p))
    :do-not-induct t)))

(defthmd m5d-original-reached-transaction-inherits-the-fitted-prefix-scalar-contract
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit))
                  (m5d-original-scalar-transaction-fits
                    (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)))
      (m5d-original-scalar-transaction-fits (m5d-inflight rom ref))))
  :hints (("Goal"
    :use ((:instance m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-fitted-prefix-transaction)
      (stories260k-fixed-rom (:e stories260k-fixed-rom) tp-reset (:e tp-reset)
       m5d-reference-cursor m5d-logical-cursor m5d-reference-cache-shadows-through
       m5d-live-coordinate-p m5d-pc-index m5d-source-block m5d-inflight tp-decode tp-transaction
       m5d-computational-prefix-at-site tp-get (tau-system)))
    :do-not-induct t)))

(defund m5d-literal-site-decode (pc i j k ell pos)
  (let ((block (m5d-source-block pc ell pos)))
    (list (nth (m5d-within-block pc) (cadr block))
          (list* (cons 'ell ell) (cons 'pos pos)
                 (m5d-loop-bindings (car block) i j k)))))

(defthmd m5d-live-prefix-transaction-is-the-literal-site-transaction
  (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
    (equal (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)
           (tp-transaction (m5d-literal-site-decode pc i j k ell pos)
             (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)
             rom tape)))
  :hints (("Goal" :use (m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position)
    :in-theory (e/d (m5d-fitted-prefix-transaction m5d-literal-site-decode)
      (m5d-live-coordinate-p m5d-source-block m5d-pc-index m5d-loop-bindings m5d-within-block
       m5d-computational-prefix-at-site tp-transaction tp-decode))
    :do-not-induct t)))

(local
 (defthm m5d-scalar-frame-get-of-put
  (equal (tp-get key (put-assoc-equal other val ram))
         (if (equal key other) val (tp-get key ram)))
  :hints (("Goal" :induct (put-assoc-equal other val ram) :in-theory (enable tp-get)))))

(defthmd m5d-read-a-scalar-after-an-original-write
  (implies (not (member-eq bank '(:rom :tape)))
    (equal (tp-read (list bank) (tp-write addr value ram) rom tape)
           (if (and (equal (car (last addr)) bank) (not (butlast addr 1)))
               (ifix value)
             (tp-read (list bank) ram rom tape))))
  :hints (("Goal" :in-theory (e/d (tp-read tp-write) (tp-get))
    :do-not-induct t)))

(defthmd m5d-original-div-result-fits-signed64
  (implies (and (signed-byte-p 64 numerator) (integerp denom))
    (signed-byte-p 64 (s14-m1-op :div numerator denom 0)))
  :hints (("Goal"
    :use ((:instance s14-positive-divisor-preserves-signed64 (divisor (max 1 denom))))
    :in-theory (e/d (s14-m1-op tp-value posp) (round signed-byte-p))
    :do-not-induct t)))

(defthmd m5d-original-tp-read-is-integer
  (integerp (tp-read addr ram rom tape))
  :hints (("Goal" :in-theory (enable tp-read)))
  :rule-classes :type-prescription)

(defthmd m5d-signed-small-range-implies-signed64
  (and (implies (signed-byte-p 17 x) (signed-byte-p 64 x))
       (implies (signed-byte-p 32 x) (signed-byte-p 64 x))
       (implies (signed-byte-p 33 x) (signed-byte-p 64 x))
       (implies (signed-byte-p 35 x) (signed-byte-p 64 x))
       (implies (signed-byte-p 40 x) (signed-byte-p 64 x))
       (implies (signed-byte-p 41 x) (signed-byte-p 64 x))
       (implies (signed-byte-p 47 x) (signed-byte-p 64 x)))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))
