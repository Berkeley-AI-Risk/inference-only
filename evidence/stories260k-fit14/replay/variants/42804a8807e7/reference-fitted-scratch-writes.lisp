; Complete literal WRITE inventory and exact original retirement widths.
(in-package "ACL2")

(include-book "reference-fitted-scratch-simple-writes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scratch-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scratch-logit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scratch-score" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scratch-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  m5d-layout m5d-literal-site-decode m5d-source-block m5d-pc-index m5d-within-block
  m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-fitted-prefix-transaction
  m5d-computational-prefix-at-site m5d-scratch-value-fits m5d-scratch-type
  tp-get tp-read tp-transaction tp-args tp-address tp-value tp-index tp-indices
  tp-plan tp-layer tp-rms tp-project tp-rope tp-attend tp-head tp-position (tau-system))))

(defconst *m5d-scratch-arithmetic-store-sites*
  '(11 15 19 43 45 46 49 51 52 54 68 72 85 99))

(local
 (defun m5d-scratch-writer-inventory-matches-exact-footprints (n)
  (or (zp n)
      (let ((pc (1- n)))
        (and (iff (cadr (nth pc *m5d-scratch-site-footprints*))
                  (or (member-equal pc *m5d-scratch-direct-store-sites*)
                      (member-equal pc *m5d-scratch-arithmetic-store-sites*)))
             (implies (equal (cadr (nth pc *m5d-scratch-site-footprints*)) :prob)
                      (equal pc 48))
             (m5d-scratch-writer-inventory-matches-exact-footprints pc))))))

(assert-event (m5d-scratch-writer-inventory-matches-exact-footprints 104))

(local
 (defthm m5d-literal-scratch-store-coverage-at-pc
  (implies (and (natp pc) (natp n) (< pc n)
                (m5d-scratch-writer-inventory-matches-exact-footprints n))
    (and (iff (cadr (nth pc *m5d-scratch-site-footprints*))
              (or (member-equal pc *m5d-scratch-direct-store-sites*)
                  (member-equal pc *m5d-scratch-arithmetic-store-sites*)))
         (implies (equal (cadr (nth pc *m5d-scratch-site-footprints*)) :prob) (equal pc 48))))
  :rule-classes nil
  :hints (("Goal" :induct (m5d-scratch-writer-inventory-matches-exact-footprints n)
    :in-theory (disable nth member-equal)))))

(local
 (defthmd m5d-fitted-scratch-write-address-bank-matches-the-template
  (let* ((tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (bank (car (nth 2 tx))))
    (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
      (and (equal bank (caadr (car (m5d-literal-site-decode pc 0 0 0 ell pos))))
           (equal (cadr (m5d-scratch-template-footprint pc ell pos))
                  (and (m5d-scratch-type bank) bank)))))
  :hints (("Goal"
    :use (m5d-live-prefix-transaction-is-the-literal-site-transaction)
    :in-theory (enable m5d-literal-site-decode m5d-scratch-template-footprint tp-transaction tp-address)
    :do-not-induct t))))

(defthm m5d-scratch-destination-inventory-covers-every-original-store
  (let* ((tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (bank (car (nth 2 tx))))
    (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
      (and (equal (and (m5d-scratch-type bank) bank)
                  (cadr (nth pc *m5d-scratch-site-footprints*)))
           (iff (m5d-scratch-type bank)
                (or (member-equal pc *m5d-scratch-direct-store-sites*)
                    (member-equal pc *m5d-scratch-arithmetic-store-sites*)))
           (implies (equal bank :prob) (equal pc 48)))))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance m5d-literal-scratch-store-coverage-at-pc (n 104))
          m5d-scratch-footprint-is-exact-at-every-legal-layer-position-and-pc
          m5d-fitted-scratch-write-address-bank-matches-the-template
          (:instance m5d-scratch-types-match-all-fitted-layout-and-observer-rows (bank :prob)))
    :in-theory (union-theories '(m5d-live-coordinate-p m5d-hardware-coordinate-p
                     (:e m5d-scratch-writer-inventory-matches-exact-footprints)
                     (:e m5d-scratch-type)
                     car-cons cdr-cons (:e equal) (:e natp) (:e <))
                    (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd m5d-fitted-every-scheduled-scratch-store-value-fits
  (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
    (m5d-scratch-write-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use ((:instance m5d-scratch-destination-inventory-covers-every-original-store (rom (stories260k-fixed-rom)))
          m5d-fitted-direct-scratch-store-values-fit
          (:instance m5d-fitted-layer-projection-mac-scratch-reads-and-writes-fit (bank :q))
          m5d-fitted-logit-scratch-mac-accumulator-and-write-fit
          m5d-fitted-score-and-max-scratch-retirements-fit
          m5d-fitted-attention-sum-and-att-scratch-retirements-fit)
    :cases ((member-eq pc *m5d-scratch-direct-store-sites*)
            (member-eq pc *m5d-scratch-arithmetic-store-sites*))
    :in-theory (union-theories '(m5d-scratch-write-fits m5d-scratch-value-fits
                     member-equal (:e member-equal) (:e equal) car-cons cdr-cons)
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd m5d-fitted-probability-store-is-the-original-positive-natural-word
  (let* ((rom (stories260k-fixed-rom))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (value (nth 3 tx)))
    (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (car (nth 2 tx)) :prob))
      (and (s14-probability-p value) (signed-byte-p 32 value) (unsigned-byte-p 31 value))))
  :hints (("Goal"
    :use ((:instance m5d-scratch-destination-inventory-covers-every-original-store (rom (stories260k-fixed-rom)))
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance m5d-original-lut-reads-a-positive-signed32-and-unsigned31-probability
            (decoded (m5d-literal-site-decode pc i j k ell pos))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom) tape))))
    :in-theory (enable m5d-literal-site-decode m5d-source-block
                       m5d-region-blocks m5d-local-blocks m5d-source-region m5d-layout m5d-within-block
                       tp-layer tp-rms tp-project tp-rope tp-attend tp-block)
    :do-not-induct t)))

(defthmd m5d-reached-every-ordinary-scratch-retirement-value-fits
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (tp-get :plan ref) (posp (tp-get :age ref)))
      (m5d-scratch-write-fits (tp-get :txn ref))))
  :hints (("Goal"
    :use (m5d-reached-scratch-write-inherits-its-fitted-prefix-value-bound
          (:instance m5d-fitted-every-scheduled-scratch-store-value-fits
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-original-scratch-site-p) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd m5d-reached-probability-writeback-fits-both-word-interpretations
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (txn (tp-get :txn ref))
         (value (nth 3 txn)))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (tp-get :plan ref) (posp (tp-get :age ref))
                  (equal (car (nth 2 txn)) :prob))
      (and (s14-probability-p value) (signed-byte-p 32 value) (unsigned-byte-p 31 value))))
  :hints (("Goal"
    :use ((:instance m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
            (rom (stories260k-fixed-rom)))
          (:instance m5d-original-positive-age-retains-the-scratch-retirement-transaction
            (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-probability-store-is-the-original-positive-natural-word
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-original-scratch-site-p) (theory 'minimal-theory))
    :do-not-induct t)))
