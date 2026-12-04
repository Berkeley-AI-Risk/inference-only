; Constant initialization, embedding, saturation, and the trained EXP lookup.
(in-package "ACL2")

(include-book "reference-fitted-scratch-transaction" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-head tp-position tp-rms tp-attend tp-project tp-rope tp-layers
  tp-read tp-decode tp-transaction tp-value tp-args tp-address tp-get
  m5d-layout m5d-source-block m5d-literal-site-decode m5d-live-coordinate-p
  m5d-fitted-prefix-transaction m5d-computational-prefix-at-site (tau-system))))

(local
 (defthm m5d-scratch-template-index-is-integer
  (integerp (tp-index x env))
  :hints (("Goal" :in-theory (enable tp-index)))
  :rule-classes :type-prescription))

(local
 (defthmd m5d-scratch-first-literal-argument-is-integer
  (implies (consp args) (integerp (cadar (tp-args args env ram rom tape))))
  :hints (("Goal" :in-theory (enable tp-args m5d-original-tp-read-is-integer)))))

(defthmd m5d-original-scratch-saturation-or-embedding-writes-signed16
  (implies (and (member-eq (caar decoded) '(:sat :embed)) (consp (cddar decoded)))
    (signed-byte-p 16 (nth 3 (tp-transaction decoded ram (stories260k-fixed-rom) tape))))
  :hints (("Goal"
    :cases ((equal (caar decoded) :sat))
    :use ((:instance m5d-scratch-first-literal-argument-is-integer
             (args (cddar decoded)) (env (cadr decoded)) (rom (stories260k-fixed-rom)))
          (:instance s14-m1-fixed-weight-and-rotary-read-have-their-signed-widths
            (w :emb) (ell 0)
            (r (cadar (tp-args (cddar decoded) (cadr decoded) ram (stories260k-fixed-rom) tape)))
            (j (cadadr (tp-args (cddar decoded) (cadr decoded) ram (stories260k-fixed-rom) tape)))))
    :in-theory (e/d (tp-transaction tp-value signed-byte-p integer-range-p) (tp-read tp-args))
    :do-not-induct t)))

(defthmd m5d-original-lut-reads-a-positive-signed32-and-unsigned31-probability
  (let ((value (nth 3 (tp-transaction decoded ram (stories260k-fixed-rom) tape))))
    (implies (and (equal (caar decoded) :lut) (consp (cddar decoded)))
      (and (s14-probability-p value) (unsigned-byte-p 31 value) (signed-byte-p 32 value))))
  :hints (("Goal"
    :use ((:instance m5d-scratch-first-literal-argument-is-integer
            (args (cddar decoded)) (env (cadr decoded)) (rom (stories260k-fixed-rom)))
          (:instance s14-m1-fixed-exp-read-is-positive-at-every-legal-index
            (i (max 0 (min 4096 (cadar
                 (tp-args (cddar decoded) (cadr decoded) ram (stories260k-fixed-rom) tape)))))))
    :in-theory (e/d (tp-transaction s14-probability-p s14-integer-between posp
                     signed-byte-p unsigned-byte-p integer-range-p)
                    (tp-read tp-args))
    :do-not-induct t)))

(local
 (defthmd m5d-scratch-small-known-write-fits-catalog
  (let* ((ins (car decoded)) (bank (caadr ins))
         (tx (tp-transaction decoded ram (stories260k-fixed-rom) tape)))
    (implies (or (and (equal (car ins) :copy) (consp (cddr ins))
                      (member-equal (caddr ins) '(0 -1099511627776))
                      (implies (equal (caddr ins) -1099511627776) (equal bank :max)))
                 (and (member-eq (car ins) '(:sat :embed)) (consp (cddr ins)))
                 (and (equal (car ins) :lut) (equal bank :prob) (consp (cddr ins))))
      (m5d-scratch-write-fits tx)))
  :hints (("Goal"
    :use (m5d-original-scratch-saturation-or-embedding-writes-signed16
          m5d-original-lut-reads-a-positive-signed32-and-unsigned31-probability)
    :expand ((tp-args (cddar decoded) (cadr decoded) ram (stories260k-fixed-rom) tape))
    :in-theory (e/d (m5d-scratch-write-fits m5d-scratch-value-fits m5d-scratch-type
                     tp-transaction tp-address tp-args tp-value tp-index
                     signed-byte-p unsigned-byte-p integer-range-p)
                    (tp-read))
    :do-not-induct t))))

(defconst *m5d-scratch-direct-store-sites*
  '(1 9 10 13 14 17 18 21 28 29 36 37 40 41 42 48 50 53 56 58 66
    67 70 71 74 83 84 87 89 97 98))

(local
 (defthmd m5d-scratch-direct-store-sites-are-the-literal-known-width-operations
  (implies (member-eq pc *m5d-scratch-direct-store-sites*)
    (let* ((ins (car (m5d-literal-site-decode pc i j k ell pos)))
           (op (car ins)) (bank (caadr ins)))
      (or (and (equal op :copy) (consp (cddr ins))
               (member-equal (caddr ins) '(0 -1099511627776))
               (implies (equal (caddr ins) -1099511627776) (equal bank :max)))
          (and (member-eq op '(:sat :embed)) (consp (cddr ins)))
          (and (equal op :lut) (equal bank :prob) (consp (cddr ins))))))
  :hints (("Goal"
    :in-theory (enable member-equal m5d-literal-site-decode m5d-source-block
                       m5d-source-region m5d-region-blocks m5d-local-blocks
                       m5d-layout m5d-within-block m5d-prefix-blocks
                       tp-position tp-head tp-layer tp-rms tp-project tp-rope tp-attend
                       tp-block take nthcdr)
    :do-not-induct t))))

(defthmd m5d-fitted-direct-scratch-store-values-fit
  (implies (and (member-eq pc *m5d-scratch-direct-store-sites*)
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-scratch-write-fits
       (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-scratch-direct-store-sites-are-the-literal-known-width-operations
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance m5d-scratch-small-known-write-fits-catalog
            (decoded (m5d-literal-site-decode pc i j k ell pos))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k)
                   ell pos (stories260k-fixed-rom) tape))))
    :in-theory (disable m5d-scratch-write-fits m5d-scratch-value-fits tp-transaction)
    :do-not-induct t)))

(defthmd m5d-reached-direct-scratch-retirement-values-fit
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
    (implies (and (member-eq pc *m5d-scratch-direct-store-sites*)
                  (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (tp-get :plan ref) (posp (tp-get :age ref)))
      (m5d-scratch-write-fits (tp-get :txn ref))))
  :hints (("Goal"
    :use (m5d-reached-scratch-write-inherits-its-fitted-prefix-value-bound
          (:instance m5d-fitted-direct-scratch-store-values-fit
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge
                                       (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-original-scratch-site-p) (theory 'minimal-theory))
    :do-not-induct t)))
