; Original RMS clearance, square accumulation, radicand and root.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value tp-count tp-root-iter
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-reached-rms-entry
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))

(local
 (defthmd m5d-scalar-square-site-layout
  (implies (and (member-equal pc '(3 60 91)) (implies (equal pc 91) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos)))
      (and (equal (m5d-source-block pc ell pos) (cadr plan))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix pc ell pos) (list (car plan)))))))
  :hints (("Goal" :cases ((equal pc 3) (equal pc 60) (equal pc 91))
    :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
               m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
               tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
               nth nthcdr take)
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-square-site-prefix-starts-after-clear
  (implies (and (member-equal pc '(3 60 91)) (natp pos) (implies (equal pc 91) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos))
           (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc i ell pos rom tape)
             (s14-reference-span i 0 (cadr plan)
                        (tp-run-block (tp-count (car plan)) (car plan) entry rom tape)
                        rom tape))))
  :hints (("Goal"
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                   (index i) (rom (stories260k-fixed-rom)))
           m5d-scalar-square-site-layout)
     :expand ((:free (p ram) (tp-run-plan (list p) ram (stories260k-fixed-rom) tape))
              (:free (ram) (tp-run-plan nil ram (stories260k-fixed-rom) tape)))
     :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix
                         s14-reached-rms-entry s14-m1-layer-state m5d-run-plan-append)
                   (m5d-region-blocks m5d-source-block tp-layer tp-rms take))
     :do-not-induct t))))

(local
 (defthmd m5d-scalar-square-prefix-fits-through-the-last-retirement
  (let* ((rom (stories260k-fixed-rom))
         (ram (m5d-computational-prefix-at-site pc n ell pos rom tape)))
    (implies (and (member-eq pc '(3 60 91)) (natp n) (<= n 64)
                  (natp pos) (implies (equal pc 91) (equal ell 0)))
      (signed-byte-p 48 (tp-read '(:ss) ram rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-scalar-square-site-prefix-starts-after-clear (i n))
          (:instance s14-every-reached-rms-square-prefix-fits-the-physical-accumulator
            (gain (m5d-site-rms-gain pc))))
    :in-theory (disable signed-byte-p m5d-site-rms-gain)
    :do-not-induct t))))

(local
 (defthm m5d-scalar-rms-setup-coordinate-facts
  (implies (and (member-equal pc '(2 3 4 5 59 60 61 62 90 91 92 93))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp i) (< i 64)
         (equal j 0) (equal k 0) (implies (<= 90 pc) (equal ell 0))
         (equal (m5d-pc-index pc ell pos i j k)
                (cond ((member-equal pc '(3 60 91)) i)
                      ((member-equal pc '(5 62 93)) 1)
                      (t 0)))))
  :rule-classes nil
  :hints (("Goal"
    :cases ((equal pc 2) (equal pc 3) (equal pc 4) (equal pc 5)
            (equal pc 59) (equal pc 60) (equal pc 61) (equal pc 62)
            (equal pc 90) (equal pc 91) (equal pc 92) (equal pc 93))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p
                     m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
                     m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                     m5d-region-blocks m5d-source-region tp-layer tp-head
                     tp-rms tp-project tp-rope tp-attend tp-block nth nthcdr)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-rms-radicand-clock-precedes-the-root-in-the-same-block
  (implies (member-equal pc '(4 61 92))
    (and (equal (m5d-source-block (1+ pc) ell pos) (m5d-source-block pc ell pos))
         (equal (m5d-prior-clock-blocks (1+ pc) ell pos)
                (m5d-prior-clock-blocks pc ell pos))
         (equal (m5d-pc-index (1+ pc) ell pos 0 0 0) 1)
         (equal (m5d-pc-index pc ell pos 0 0 0) 0)))
  :hints (("Goal" :cases ((equal pc 4) (equal pc 61))
    :in-theory (e/d (m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
                     m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                     m5d-region-blocks m5d-source-region m5d-prior-clock-blocks m5d-previous-regions)
                    (tp-layer tp-head))
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-rms-setup-literal-transactions
  (let* ((ins (m5d-literal-site-decode pc i j k ell pos))
         (ss (tp-read '(:ss) ram rom tape))
         (x (tp-read (list :x i) ram rom tape))
         (d (tp-read '(:den) ram rom tape)))
    (implies (and (member-equal pc '(2 3 4 5 59 60 61 62 90 91 92 93)) (natp i))
      (equal (tp-transaction ins ram rom tape)
             (cond ((member-equal pc '(2 59 90))
                    (list :copy '((:immediate 0)) '(:ss) 0))
                   ((member-equal pc '(3 60 91))
                    (list :mac (list (list '(:ss) ss) (list (list :x i) x) (list (list :x i) x))
                          '(:ss) (s14-m1-op :mac ss x x)))
                   ((member-equal pc '(4 61 92))
                    (list :mac (list '(:immediate 10737) (list '(:ss) ss) '(:immediate 256))
                          '(:den) (s14-m1-op :mac 10737 ss 256)))
                   (t (list :isqrt (list (list '(:den) d)) '(:den)
                            (s14-m1-op :isqrt d 0 0)))))))
  :hints (("Goal"
    :cases ((equal pc 2) (equal pc 3) (equal pc 4) (equal pc 5)
            (equal pc 59) (equal pc 60) (equal pc 61) (equal pc 62)
            (equal pc 90) (equal pc 91) (equal pc 92) (equal pc 93))
    :in-theory (e/d (m5d-literal-site-decode m5d-loop-bindings m5d-source-block
                     m5d-within-block m5d-layout m5d-region-blocks m5d-local-blocks m5d-source-region
                     tp-layer tp-head tp-rms tp-project tp-attend tp-rope tp-block
                     tp-transaction tp-args tp-address tp-index tp-indices tp-get tp-value s14-m1-op)
                    (tp-root-iter tp-read tp-write))
    :do-not-induct t))))

(local
 (defthm m5d-root-trial-at-least-one-is-at-most-its-square
  (implies (and (integerp trial) (<= 1 trial)) (<= trial (* trial trial)))
  :hints (("Goal" :nonlinearp t))
  :rule-classes :linear))

(local
 (defthmd m5d-root-iteration-keeps-a-natural-lower-bound-on-the-radicand
  (implies (and (natp rad) (natp acc) (<= acc rad))
    (and (natp (tp-root-iter rad bit acc))
         (<= (tp-root-iter rad bit acc) rad)))
  :hints (("Goal" :induct (tp-root-iter rad bit acc) :in-theory (enable tp-root-iter))
          ("Subgoal *1/2" :nonlinearp t :use ((:instance m5d-root-trial-at-least-one-is-at-most-its-square
                                 (trial (+ acc (ash 1 (1- bit))))))))))

(defthmd m5d-original-u45-radicand-root-fits-signed48
  (implies (unsigned-byte-p 45 rad)
    (signed-byte-p 48 (s14-m1-op :isqrt rad 0 0)))
  :hints (("Goal"
    :use ((:instance m5d-root-iteration-keeps-a-natural-lower-bound-on-the-radicand
            (acc 0) (bit (integer-length rad))))
    :in-theory (e/d (s14-m1-op tp-value signed-byte-p unsigned-byte-p integer-range-p)
                    (tp-root-iter integer-length))
    :do-not-induct t)))

(local
 (defthmd m5d-rms-setup-post-write-value-in-the-next-canonical-state
  (let* ((rom (stories260k-fixed-rom))
         (ix (m5d-pc-index pc ell pos i j k))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (square (member-equal pc '(3 60 91)))
         (next (if square pc (1+ pc)))
         (addr (if square '(:ss) '(:den))))
    (implies (and (member-equal pc '(3 4 60 61 91 92))
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (equal (tp-read addr (m5d-computational-prefix-at-site next (1+ ix) ell pos rom tape) rom tape)
             (ifix (nth 3 tx)))))
  :hints (("Goal"
    :cases ((equal pc 3) (equal pc 4) (equal pc 60) (equal pc 61) (equal pc 91) (equal pc 92))
    :use (m5d-scalar-rms-setup-coordinate-facts m5d-scalar-rms-radicand-clock-precedes-the-root-in-the-same-block
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance m5d-scalar-rms-setup-literal-transactions (rom (stories260k-fixed-rom))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom) tape)))
          (:instance m5dp-adjacent-pc-within-one-block-is-one-original-transaction
            (next (if (member-equal pc '(3 60 91)) pc (1+ pc)))
            (index (m5d-pc-index pc ell pos i j k)) (rom (stories260k-fixed-rom))))
    :in-theory (enable m5d-fitted-prefix-transaction m5d-read-a-scalar-after-an-original-write
                       m5d-scalar-rms-setup-literal-transactions)
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-rms-setup-writes-are-integers
  (let ((tx (tp-transaction (m5d-literal-site-decode pc i j k ell pos) ram rom tape)))
    (implies (and (member-equal pc '(3 4 60 61 91 92)) (natp i))
      (integerp (nth 3 tx))))
  :hints (("Goal" :use (m5d-scalar-rms-setup-literal-transactions)
    :in-theory (enable s14-m1-op tp-value m5d-original-tp-read-is-integer)
    :do-not-induct t))))


(local
 (defthmd m5d-rms-narrow-radicand-and-square-sum-fit
  (and (implies (unsigned-byte-p 45 v) (signed-byte-p 48 v))
       (implies (signed-byte-p 47 v) (signed-byte-p 48 v)))
  :hints (("Goal" :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p)))))

(local
 (defthmd m5d-fitted-rms-clear-scalar-transactions-fit
  (implies (and (member-eq pc '(2 59 90))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :cases ((equal pc 2) (equal pc 59) (equal pc 90))
    :use (m5d-scalar-rms-setup-coordinate-facts
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-scalar-rms-setup-literal-transactions
                     m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     )
                    (signed-byte-p unsigned-byte-p m5d-pc-index))
    :do-not-induct t))))

(local
 (defthmd m5d-fitted-rms-square-scalar-transactions-fit
  (implies (and (member-eq pc '(3 60 91))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :cases ((equal pc 3) (equal pc 60) (equal pc 91))
    :use (m5d-scalar-rms-setup-coordinate-facts
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          m5d-rms-setup-post-write-value-in-the-next-canonical-state
          (:instance m5d-scalar-square-prefix-fits-through-the-last-retirement (n i))
          (:instance m5d-scalar-square-prefix-fits-through-the-last-retirement (n (1+ i)))
          (:instance m5d-scalar-rms-setup-writes-are-integers (rom (stories260k-fixed-rom)) (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k)
                   ell pos (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-scalar-rms-setup-literal-transactions
                     m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     )
                    (signed-byte-p unsigned-byte-p m5d-pc-index))
    :do-not-induct t))))

(local
 (defthmd m5d-fitted-rms-radicand-scalar-transactions-fit
  (implies (and (member-eq pc '(4 61 92))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :cases ((equal pc 4) (equal pc 61) (equal pc 92))
    :use (m5d-scalar-rms-setup-coordinate-facts
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          m5d-scalar-rms-radicand-clock-precedes-the-root-in-the-same-block
          m5d-rms-setup-post-write-value-in-the-next-canonical-state
          m5dp-all-original-radicand-macs-receive-a-signed47-square-sum
          (:instance m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock (pc (1+ pc)))
          (:instance m5d-scalar-rms-setup-writes-are-integers (rom (stories260k-fixed-rom)) (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k)
                   ell pos (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-scalar-rms-setup-literal-transactions
                     m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     m5d-rms-narrow-radicand-and-square-sum-fit)
                    (signed-byte-p unsigned-byte-p m5d-pc-index))
    :do-not-induct t))))

(local
 (defthmd m5d-fitted-rms-root-scalar-transactions-fit
  (implies (and (member-eq pc '(5 62 93))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :cases ((equal pc 5) (equal pc 62) (equal pc 93))
    :use (m5d-scalar-rms-setup-coordinate-facts
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock
          (:instance m5d-original-u45-radicand-root-fits-signed48 (rad (tp-read '(:den) (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k)
                   ell pos (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-scalar-rms-setup-literal-transactions
                     m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     m5d-rms-narrow-radicand-and-square-sum-fit m5d-pc-index
                     m5d-flat-index m5d-body-width m5d-within-block m5d-layout)
                    (signed-byte-p unsigned-byte-p m5d-pc-dim))
    :do-not-induct t))))

(defthmd m5d-fitted-rms-setup-scalar-transactions-fit
  (implies (and (member-equal pc '(2 3 4 5 59 60 61 62 90 91 92 93))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-fitted-rms-clear-scalar-transactions-fit
          m5d-fitted-rms-square-scalar-transactions-fit
          m5d-fitted-rms-radicand-scalar-transactions-fit
          m5d-fitted-rms-root-scalar-transactions-fit)
    :in-theory (union-theories '(member-equal) (theory 'minimal-theory))
    :do-not-induct t)))
