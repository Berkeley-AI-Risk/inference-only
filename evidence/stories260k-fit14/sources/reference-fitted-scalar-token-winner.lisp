; The literal token load, embedding, and four final argmax clocks.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-position tp-layers tp-head tp-layer tp-attend tp-rms tp-project tp-rope
  tp-run-plan tp-run-block tp-decode tp-transaction tp-read tp-write tp-get
  s14-reference-span s14-reference-span-is-the-m1-block-suffix
  s14-run-token-prefix s14-trained-logit-state s14-trained-winner-prefix s14-trained-winner-seed
  m5d-computational-prefix-at-site m5d-fitted-prefix-transaction m5d-literal-site-decode
  m5d-source-block m5d-pc-index m5d-layout m5d-live-coordinate-p (tau-system))))

(local
 (defthmd m5d-token-tape-word-is-an-unsigned-nine-bit-vocabulary-id
  (implies (and (m5dp-token-list-p tape) (natp pos))
    (unsigned-byte-p 9 (ifix (nth pos tape))))
  :hints (("Goal" :induct (nth pos tape)
    :in-theory (enable m5dp-token-list-p unsigned-byte-p nth)))))

(local
 (defthmd m5d-unsigned-token-and-best-fit-the-signed-observer-lanes
  (and (implies (unsigned-byte-p 9 token) (signed-byte-p 10 token))
       (implies (signed-byte-p 40 best) (signed-byte-p 48 best))
       (implies (and (natp index) (< index 512)) (signed-byte-p 10 index))
       (implies (and (signed-byte-p 40 x) (signed-byte-p 40 y))
                (signed-byte-p 48 (max x y))))
  :hints (("Goal" :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p)))))

(local
 (defthmd m5d-token-literal-load-and-embed-fit
  (let* ((ins (m5d-literal-site-decode pc i j k ell pos))
         (rom (stories260k-fixed-rom)))
    (implies (and (member-eq pc '(0 1)) (natp pos)
                  (if (equal pc 0)
                      (signed-byte-p 10 (ifix (nth pos tape)))
                    (signed-byte-p 10 (tp-read '(:token) ram rom tape))))
      (m5d-original-scalar-transaction-fits (tp-transaction ins ram rom tape))))
  :hints (("Goal" :cases ((equal pc 0))
    :in-theory (e/d (m5d-literal-site-decode m5d-loop-bindings m5d-source-block
                     m5d-within-block m5d-layout m5d-region-blocks m5d-local-blocks
                     m5d-source-region m5d-prefix-blocks tp-position tp-block
                     tp-transaction tp-args tp-address tp-index tp-indices tp-get tp-value
                     m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width tp-read)
                    (tp-layers signed-byte-p stories260k-fixed-rom))
    :do-not-induct t))))

(defthmd m5d-fitted-token-scalar-transactions-fit-the-reached-tape
  (implies (and (member-eq pc '(0 1)) (m5dp-token-list-p tape)
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal" :cases ((equal pc 0))
    :use ((:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          m5d-token-tape-word-is-an-unsigned-nine-bit-vocabulary-id
          (:instance m5d-unsigned-token-and-best-fit-the-signed-observer-lanes (token (ifix (nth pos tape))))
          (:instance m5dp-the-original-embedding-at-every-index-uses-the-token-from-that-tape-position
            (index (m5d-pc-index pc ell pos i j k)) (rom (stories260k-fixed-rom)))
          (:instance m5d-token-literal-load-and-embed-fit
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p)
                   (m5d-pc-dim m5d-pc-slot signed-byte-p unsigned-byte-p))
    :do-not-induct t)))

(local
 (defthm m5d-live-winner-pcs-use-the-literal-head-coordinates
  (implies (and (member-eq pc '(100 101 102 103))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (equal ell 0) (natp pos) (natp i) (< i 512) (equal j 0) (equal k 0)
         (equal (m5d-pc-index pc ell pos i j k)
                (case pc (100 0) (101 1) (102 (* 2 i)) (otherwise (+ 1 (* 2 i)))))))
  :rule-classes nil
  :hints (("Goal" :cases ((equal pc 100) (equal pc 101) (equal pc 102) (equal pc 103))
    :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                       m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width
                       m5d-layout m5d-source-block m5d-region-blocks m5d-local-blocks
                       m5d-source-region tp-head tp-rms tp-block)
    :do-not-induct t))))

(local
 (defthmd m5d-fitted-winner-head-shape
  (implies (member-equal pc '(100 102 103))
    (and (equal (m5d-source-block pc 0 pos)
                (if (equal pc 100) (nth 6 (tp-head pos)) (s14-final-winner-block pos)))
         (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc 0 pos))
                (if (equal pc 100)
                    (take 6 (tp-head pos))
                  (append (take 6 (tp-head pos)) (list (nth 6 (tp-head pos))))))))
  :hints (("Goal" :cases ((equal pc 100) (equal pc 102) (equal pc 103))
    :in-theory (enable m5d-source-block m5d-region-blocks m5d-local-blocks m5d-source-region
                       m5d-layout tp-head tp-rms tp-block s14-final-winner-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-fitted-winner-seed-and-fold-are-the-real-head-blocks
  (let* ((rom (stories260k-fixed-rom))
         (entry (s14-run-token-prefix (1+ pos) 0 nil rom tape)))
    (implies (and (natp pos) (member-equal pc '(100 102 103)))
      (equal (m5d-computational-prefix-at-site pc index 0 pos rom tape)
             (if (equal pc 100)
                 (s14-reference-span index 0 (nth 6 (tp-head pos))
                    (s14-trained-logit-state pos entry tape) rom tape)
               (s14-reference-span index 0 (s14-final-winner-block pos)
                    (s14-trained-winner-seed pos entry tape) rom tape)))))
  :hints (("Goal" :cases ((equal pc 100) (equal pc 102) (equal pc 103))
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (ell 0) (rom (stories260k-fixed-rom)))
          m5d-fitted-winner-head-shape
          (:instance s14-head-seeds-best-with-logit-zero-and-winner-with-index-zero
            (ram (s14-trained-logit-state pos (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape) tape))
            (rom (stories260k-fixed-rom))))
    :expand ((:free (blk st) (tp-run-plan (list blk) st (stories260k-fixed-rom) tape))
             (:free (st) (tp-run-plan nil st (stories260k-fixed-rom) tape)))
    :in-theory (e/d (m5d-run-plan-append s14-trained-logit-state s14-trained-winner-seed)
                    (tp-run-plan tp-count s14-reference-span m5d-region-blocks take))
    :do-not-induct t))))

(local
 (defthmd m5d-winner-prefix-reads-the-trained-logit
  (let* ((rom (stories260k-fixed-rom))
         (seed (s14-trained-winner-seed pos entry tape))
         (ram (s14-reference-span n 0 (s14-final-winner-block pos) seed rom tape)))
    (equal (tp-read (list :logit i) ram rom tape)
           (tp-read (list :logit i) (s14-trained-logit-state pos entry tape) rom tape)))
  :hints (("Goal"
    :use ((:instance m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
            (bank :logit) (q i) (i 0) (block (s14-final-winner-block pos))
            (ram (s14-trained-winner-seed pos entry tape)) (rom (stories260k-fixed-rom))))
    :in-theory (enable s14-trained-winner-seed s14-final-winner-block tp-block
                       s14-body-does-not-write-bank s14-read-an-indexed-bank-survives-different-bank-write)
    :do-not-induct t))))

(local
 (defthmd m5d-winner-first-write-frames-the-best-within-the-row
  (let* ((rom (stories260k-fixed-rom))
         (seed (s14-trained-winner-seed pos entry tape))
         (block (s14-final-winner-block pos))
         (even (s14-trained-winner-prefix i pos entry tape))
         (odd (s14-reference-span (+ 1 (* 2 i)) 0 block seed rom tape)))
    (implies (natp i)
      (equal (tp-read '(:best) odd rom tape) (tp-read '(:best) even rom tape))))
  :hints (("Goal"
    :use ((:instance s14-reference-span-split
            (n (* 2 i)) (m 1) (i 0) (block (s14-final-winner-block pos))
            (ram (s14-trained-winner-seed pos entry tape)) (rom (stories260k-fixed-rom)))
          (:instance s14-row-major-digits (r i) (cols 2) (j 0)))
    :expand ((:free (idx blk st) (s14-reference-span 1 idx blk st (stories260k-fixed-rom) tape)))
    :in-theory (e/d (s14-trained-winner-prefix s14-final-winner-block tp-block tp-decode
                     tp-transaction tp-loop-env tp-product tp-address tp-args tp-index tp-indices tp-get
                     m5d-read-a-scalar-after-an-original-write s14-empty-reference-span)
                    (mod floor tp-value))
    :do-not-induct t))))

(local
 (defthmd m5d-winner-literal-transactions-fit-from-the-trained-register-widths
  (let* ((rom (stories260k-fixed-rom))
         (dec (m5d-literal-site-decode pc i 0 0 0 pos)))
    (implies (and (member-eq pc '(100 101 102 103)) (natp i) (< i 512)
                  (implies (equal pc 100)
                           (signed-byte-p 40 (tp-read '(:logit 0) ram rom tape)))
                  (implies (member-eq pc '(102 103))
                           (and (signed-byte-p 40 (tp-read (list :logit i) ram rom tape))
                                (signed-byte-p 40 (tp-read '(:best) ram rom tape))))
                  (implies (equal pc 102) (unsigned-byte-p 9 (tp-read '(:winner) ram rom tape))))
      (m5d-original-scalar-transaction-fits (tp-transaction dec ram rom tape))))
  :hints (("Goal" :cases ((equal pc 100) (equal pc 101) (equal pc 102) (equal pc 103))
    :use ((:instance m5d-unsigned-token-and-best-fit-the-signed-observer-lanes
            (token (tp-read '(:winner) ram (stories260k-fixed-rom) tape))
            (best (tp-read '(:best) ram (stories260k-fixed-rom) tape))
            (x (tp-read (list :logit i) ram (stories260k-fixed-rom) tape))
            (y (tp-read '(:best) ram (stories260k-fixed-rom) tape)) (index i))
          (:instance m5d-unsigned-token-and-best-fit-the-signed-observer-lanes
            (best (tp-read '(:logit 0) ram (stories260k-fixed-rom) tape))
            (x (tp-read '(:best) ram (stories260k-fixed-rom) tape))
            (y (tp-read (list :logit i) ram (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-literal-site-decode m5d-loop-bindings m5d-source-block
                     m5d-within-block m5d-layout m5d-region-blocks m5d-local-blocks m5d-source-region
                     tp-head tp-rms tp-block tp-transaction tp-args tp-address tp-index tp-indices tp-get tp-value
                     m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width)
                    (signed-byte-p unsigned-byte-p))
    :do-not-induct t))))

(defthmd m5d-fitted-winner-scalar-transactions-fit
  (implies (and (member-eq pc '(100 101 102 103))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal" :cases ((equal pc 100) (equal pc 101) (equal pc 102) (equal pc 103))
    :use (m5d-live-winner-pcs-use-the-literal-head-coordinates
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-winner-seed-and-fold-are-the-real-head-blocks
            (index (m5d-pc-index pc ell pos i j k)))
          (:instance m5d-winner-literal-transactions-fit-from-the-trained-register-widths
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom) tape)))
          (:instance s14-all-512-real-trained-logits-fit-their-banks-from-arbitrary-ram
            (token 0) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
          (:instance s14-all-512-real-trained-logits-fit-their-banks-from-arbitrary-ram
            (token i) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
          (:instance s14-every-reached-final-prefix-stores-a-u9-winning-token-and-its-signed40-maximum
            (n i) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
          (:instance m5d-winner-first-write-frames-the-best-within-the-row
            (entry (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
          (:instance m5d-winner-prefix-reads-the-trained-logit
            (n (m5d-pc-index pc ell pos i j k))
            (entry (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape))))
    :in-theory (e/d (s14-head-winner-answer s14-empty-reference-span s14-trained-logit-state
                     s14-trained-winner-prefix)
                    (signed-byte-p unsigned-byte-p m5d-region-blocks take))
    :do-not-induct t)))
