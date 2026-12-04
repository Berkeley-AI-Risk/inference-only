; Range of the original (untruncated) scalar source of EMBED and EXP.
(in-package "ACL2")

(include-book "reference-fitted-attention-score-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-embedding-token-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-product-source-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-run-plan tp-run-block tp-read tp-write tp-decode tp-transaction tp-get
  tp-reset (:e tp-reset) tp-slot tp-layer tp-position tp-attend
  m5d-reference-cache-shadows-through m5d-reference-cursor m5d-logical-cursor
  m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-inflight m5d-source-block
  m5d-pc-index m5d-layout m5d-prior-clock-blocks m5d-computational-prefix-at-site
  s14-reference-span s14-reference-span-is-the-m1-block-suffix (tau-system))))

(local
 (defthmd m5d-aligned-original-scalar-fetch-decodes-the-fitted-site
  (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                (equal (m5d-reference-cursor ref)
                       (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))))
    (equal (tp-decode (car (tp-get :plan ref)) (nfix (tp-get :index ref)))
           (tp-decode (m5d-source-block pc ell pos)
                      (m5d-pc-index pc ell pos i j k))))
  :hints (("Goal" :use (m5d-live-index-and-slot-of-current-plan)
    :in-theory (e/d (m5d-reference-cursor m5d-logical-cursor m5d-live-law
                     m5d-pc-index m5d-pc-dim m5d-within-block m5d-body-width)
                    (m5d-flat-index m5d-remaining-plan))
    :do-not-induct t))))

(local
 (defthmd m5d-exp-embedding-first-source-is-the-literal-scalar
  (let* ((block (m5d-source-block pc ell pos))
         (decoded (tp-decode block (m5d-pc-index pc ell pos i j k)))
         (bank (if (equal pc 1) :token :a)))
    (implies (and (member-equal pc '(1 48 76))
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (equal (cadar (cadr (tp-transaction decoded ram rom tape)))
             (tp-read (list bank) ram rom tape))))
  :hints (("Goal" :cases ((equal pc 1) (equal pc 48) (equal pc 76))
    :use (m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position)
    :in-theory (enable tp-transaction tp-args tp-address tp-indices tp-index m5d-loop-bindings
                       m5d-within-block m5d-layout m5d-source-block m5d-region-blocks
                       m5d-local-blocks m5d-source-region m5d-prefix-blocks
                       tp-position tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-equal-transactions-have-the-same-first-source
  (implies (equal left right)
           (equal (cadar (cadr left)) (cadar (cadr right))))
  :hints (("Goal" :in-theory (theory 'minimal-theory)))))

(defthmd m5d-original-exp-and-embedding-scalar-reads-equal-their-fitted-prefix-reads
  (let* ((ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref))
         (ram (m5d-computational-prefix-at-site pc
                       (m5d-pc-index pc ell pos i j k) ell pos rom tape))
         (addr (list (if (equal pc 1) :token :a))))
    (implies (and (member-equal pc '(1 48 76))
                  (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (equal (tp-read addr (tp-get :ram ref) rom tape)
             (tp-read addr ram rom tape))))
  :hints (("Goal"
    :use (m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
          (:instance m5d-aligned-original-scalar-fetch-decodes-the-fitted-site
            (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
          (:instance m5d-exp-embedding-first-source-is-the-literal-scalar
            (ram (tp-get :ram (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))))
          (:instance m5d-exp-embedding-first-source-is-the-literal-scalar
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom
                    (tp-get :tape (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))))
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))))
          (:instance m5d-equal-transactions-have-the-same-first-source
            (left (m5d-inflight rom (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
            (right (tp-transaction
                     (tp-decode (m5d-source-block pc ell pos) (m5d-pc-index pc ell pos i j k))
                     (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom
                       (tp-get :tape (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
                     rom (tp-get :tape (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))))))
    :in-theory (enable m5d-inflight)
    :do-not-induct t)))

(defthmd m5d-original-reached-pc1-embedding-token-read-fits-unsigned9
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref)))
    (implies (and (m5d-live-coordinate-p 1 age i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 1 age i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (unsigned-byte-p 9 (tp-read '(:token) (tp-get :ram ref) rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-original-exp-and-embedding-scalar-reads-equal-their-fitted-prefix-reads
             (pc 1) (rom (stories260k-fixed-rom)))
          (:instance m5dp-every-original-pc1-token-register-from-a-pin-prefix-is-a-true-9-bit-address
             (index (m5d-pc-index 1 ell pos i j k))))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p)
                    (m5d-pc-dim m5d-pc-slot unsigned-byte-p))
    :do-not-induct t)))

(local
 (defthmd m5d-pc48-is-the-next-clock-ordered-operation-after-pc47
  (implies (m5d-live-coordinate-p 48 age i j k ell pos limit)
    (and (m5d-live-coordinate-p 47 0 i j k ell pos limit)
         (natp (m5d-pc-index 47 ell pos i j k))
         (equal (m5d-pc-index 48 ell pos i j k)
                (1+ (m5d-pc-index 47 ell pos i j k)))
         (equal (m5d-source-block 48 ell pos) (m5d-source-block 47 ell pos))
         (equal (m5d-prior-clock-blocks 48 ell pos)
                (m5d-prior-clock-blocks 47 ell pos))))
  :hints (("Goal"
    :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p
                       m5d-pc-index m5d-pc-dim m5d-pc-slot m5d-flat-index tp-slot
                       m5d-prior-clock-blocks m5d-previous-regions m5d-source-block m5d-region-blocks
                       m5d-local-blocks m5d-source-region m5d-within-block
                       m5d-body-width m5d-layout m5d-prefix-blocks
                       tp-layer tp-rms tp-project tp-rope tp-attend tp-block nthcdr)
    :nonlinearp t :do-not-induct t))))

(local
 (defthm m5d-scalar-fetch-tp-get-of-put-assoc
  (equal (tp-get key (put-assoc-equal other val ram))
         (if (equal key other) val (tp-get key ram)))
  :hints (("Goal" :induct (put-assoc-equal other val ram) :in-theory (enable tp-get)))))

(local
 (defthmd m5d-scalar-read-after-writing-the-same-scalar
  (equal (tp-read '(:a) (tp-write '(:a) val ram) rom tape) (ifix val))
  :hints (("Goal" :in-theory (e/d (tp-read tp-write) (tp-get))))))

(local
 (defthmd m5d-pc47-stores-the-exact-max-minus-score
  (let* ((block (m5d-source-block 47 ell pos))
         (index (m5d-pc-index 47 ell pos i j k))
         (tx (tp-transaction (tp-decode block index) ram rom tape)))
    (implies (m5d-live-coordinate-p 47 age i j k ell pos limit)
      (equal (tp-read '(:a) (tp-write (nth 2 tx) (nth 3 tx) ram) rom tape)
             (- (tp-read (list :max i) ram rom tape)
                (tp-read (list :score i j) ram rom tape)))))
  :hints (("Goal"
    :use ((:instance m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position (pc 47))
          (:instance m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate (pc 47)))
    :in-theory (e/d (m5d-scalar-read-after-writing-the-same-scalar
                       m5d-loop-bindings m5d-within-block m5d-layout m5d-source-block
                       m5d-region-blocks m5d-local-blocks m5d-source-region
                       tp-layer tp-rms tp-project tp-rope tp-attend tp-block nthcdr
                       tp-transaction tp-address tp-indices tp-args tp-index tp-value tp-get)
                    (tp-read tp-write))
    :do-not-induct t))))

(local
 (defthmd m5d-pc48-a-is-the-preceding-original-difference
  (let* ((before (m5d-computational-prefix-at-site 47
                   (m5d-pc-index 47 ell pos i j k) ell pos rom tape))
         (after (m5d-computational-prefix-at-site 48
                  (m5d-pc-index 48 ell pos i j k) ell pos rom tape)))
    (implies (m5d-live-coordinate-p 48 age i j k ell pos limit)
      (equal (tp-read '(:a) after rom tape)
             (- (tp-read (list :max i) before rom tape)
                (tp-read (list :score i j) before rom tape)))))
  :hints (("Goal"
    :use (m5d-pc48-is-the-next-clock-ordered-operation-after-pc47
          (:instance m5dp-adjacent-pc-within-one-block-is-one-original-transaction
            (pc 47) (next 48) (index (m5d-pc-index 47 ell pos i j k)))
          (:instance m5d-pc47-stores-the-exact-max-minus-score
            (age 0)
            (ram (m5d-computational-prefix-at-site 47
                   (m5d-pc-index 47 ell pos i j k) ell pos rom tape))))
    :do-not-induct t))))

(defthmd m5d-fitted-pc48-prefix-a-fits-signed64
  (implies (m5d-live-coordinate-p 48 age i j k ell pos limit)
    (signed-byte-p 64
      (tp-read '(:a) (m5d-computational-prefix-at-site 48
                       (m5d-pc-index 48 ell pos i j k) ell pos rom tape) rom tape)))
  :hints (("Goal"
    :use (m5d-pc48-is-the-next-clock-ordered-operation-after-pc47
          m5d-pc48-a-is-the-preceding-original-difference
          (:instance m5d-live-pc47-original-score-and-max-reads-fit-the-fitted-signed-lanes (age 0)))
    :in-theory (enable signed-byte-p integer-range-p)
    :do-not-induct t)))

(local
 (defthmd m5d-pc76-is-the-second-operation-of-the-current-swiglu-row
  (and (equal (m5d-pc-index 76 ell pos i 0 0) (+ 1 (* 9 i)))
       (equal (m5d-source-block 76 ell pos) (s14-swiglu-block ell pos))
       (equal (take (car (m5d-layout 76)) (m5d-region-blocks 76 ell pos))
              (take 38 (tp-layer ell pos))))
  :hints (("Goal"
    :in-theory (enable m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
                       m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                       m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project
                       tp-rope tp-attend tp-block s14-swiglu-block nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-pc76-prefix-follows-the-first-write-in-the-reached-swiglu-row
  (let* ((rom (stories260k-fixed-rom))
         (index (m5d-pc-index 76 ell pos i 0 0))
         (entry (s14-reset-layer-entry pos ell rom tape))
         (row (s14-reached-swiglu-row i ell pos entry rom tape)))
    (implies (and (natp pos) (natp i))
      (equal (m5d-computational-prefix-at-site 76 index ell pos rom tape)
             (s14-reference-span 1 (* 9 i) (s14-swiglu-block ell pos) row rom tape))))
  :hints (("Goal"
    :use (m5d-pc76-is-the-second-operation-of-the-current-swiglu-row
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (pc 76) (index (m5d-pc-index 76 ell pos i 0 0)) (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 9 i)) (m 1) (i 0) (block (s14-swiglu-block ell pos))
            (ram (s14-m1-layer-state 38 ell pos
                    (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                    (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (s14-reached-swiglu-row s14-m1-layer-state) (m5d-layout take))
    :do-not-induct t))))

(local
 (defthm m5d-live-pc76-swiglu-row-coordinates
  (implies (m5d-live-coordinate-p 76 age i j k ell pos limit)
    (and (natp i) (< i 172) (equal j 0) (equal k 0) (natp ell) (natp pos)))
  :rule-classes nil
  :hints (("Goal"
    :use (m5d-pc76-is-the-second-operation-of-the-current-swiglu-row)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p
                    m5d-pc-dim)
                   (m5d-pc-slot s14-swiglu-block m5d-source-block))
    :do-not-induct t))))

(local
 (defthmd m5d-swiglu-a-after-the-abs-is-the-original-gate-magnitude
  (implies (natp i)
    (equal (tp-read '(:a) (s14-reference-span 1 (* 9 i) (s14-swiglu-block ell pos) ram rom tape) rom tape)
           (abs (tp-read (list :gate i) ram rom tape))))
  :hints (("Goal"
    :use ((:instance s14-real-swiglu-span-equals-its-clock-ordered-operations (n 1)))
    :expand ((s14-swiglu-prefix 1 i ram rom tape) (s14-swiglu-prefix 0 i ram rom tape))
    :in-theory (enable s14-swiglu-cell-step s14-m1-op tp-value
                       m5d-scalar-read-after-writing-the-same-scalar)
    :do-not-induct t))))

(defthmd m5d-fitted-pc76-prefix-a-fits-signed64
  (let* ((rom (stories260k-fixed-rom))
         (index (m5d-pc-index 76 ell pos i j k)))
    (implies (m5d-live-coordinate-p 76 age i j k ell pos limit)
      (signed-byte-p 64
        (tp-read '(:a) (m5d-computational-prefix-at-site 76 index ell pos rom tape) rom tape))))
  :hints (("Goal"
    :use (m5d-live-pc76-swiglu-row-coordinates
          m5d-pc76-prefix-follows-the-first-write-in-the-reached-swiglu-row
          (:instance m5d-swiglu-a-after-the-abs-is-the-original-gate-magnitude
            (ram (s14-reached-swiglu-row i ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-swiglu-reads-a16-for-every-row-and-leaves-w2-only-a16-inputs
            (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (signed-byte-p integer-range-p) (s14-reached-swiglu-row s14-reset-layer-entry))
    :do-not-induct t)))

(defthmd m5d-original-reached-exp-age-one-a-read-fits-signed64
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (tape (tp-get :tape ref)))
    (implies (and (or (equal pc 48) (equal pc 76))
                  (m5d-live-coordinate-p pc 1 i j k ell pos limit)
                  (equal (m5d-reference-cursor ref)
                         (m5d-logical-cursor (list 1 0 pc 1 i j k ell pos limit)))
                  (equal (len tape) (1+ limit)))
      (signed-byte-p 64 (tp-read '(:a) (tp-get :ram ref) rom tape))))
  :hints (("Goal"
    :cases ((equal pc 48))
    :use ((:instance m5d-original-exp-and-embedding-scalar-reads-equal-their-fitted-prefix-reads
             (age 1) (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-pc48-prefix-a-fits-signed64
             (age 1) (rom (stories260k-fixed-rom))
             (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge (stories260k-fixed-rom) (tp-reset) nil nil)))))
          (:instance m5d-fitted-pc76-prefix-a-fits-signed64
             (age 1)
             (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (disable signed-byte-p)
    :do-not-induct t)))
