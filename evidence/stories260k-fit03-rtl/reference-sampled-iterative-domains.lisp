(in-package "ACL2")
(include-book "reference-sampled-rms-divisor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reference-fitted-scalar-contract/reference-fitted-scalar-contract"
              :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../reference-fitted-attention-divisor/reference-fitted-attention-divisor"
              :dir :fit14-scratch-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reference-fitted-swiglu-divisor/reference-fitted-swiglu-divisor"
              :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (in-theory
        (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                 tp-run-plan tp-run-block tp-read tp-write tp-decode tp-transaction
                 m5d-computational-prefix-at-site m5d-fitted-prefix-transaction
                 m5d-pc-index m5d-pc-slot m5d-pc-dim m5d-source-block m5d-live-coordinate-p
                 signed-byte-p unsigned-byte-p (tau-system))))

(local (defthm s03-the-numerical-iterative-sites-use-the-fitted-root-and-divider-coordinates
  (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
    (and (natp ell) (< ell 5) (natp pos) (< pos 128)
         (implies (member-equal pc '(93 96)) (equal ell 0))
         (implies (member-equal pc '(5 62 93)) (and (equal i 0) (equal j 0) (equal k 0)))
         (implies (equal pc 52) (and (natp i) (< i 64)))
         (implies (equal pc 82) (and (natp i) (< i 172) (equal j 0) (equal k 0)))))
  :hints (("Goal"
           :cases ((equal pc 5) (equal pc 62) (equal pc 93) (equal pc 52) (equal pc 82))
           :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                              m5d-source-block m5d-layout m5d-region-blocks m5d-local-blocks m5d-source-region
                              tp-layer tp-head tp-rms tp-project tp-attend tp-rope tp-block)
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-an-attention-divider-coordinate-selects-one-of-eight-heads
  (implies (and (natp i) (< i 64))
    (and (natp (floor i 8)) (< (floor i 8) 8)))
  :hints (("Goal"
           :use ((:instance floor-bounded-by-/ (x i) (y 8)))
           :in-theory (disable floor)
           :do-not-induct t))))

;; The reference computation before greedy selection or seeded sampling is the
;; same fitted numerical program. Identify the operands of its iterative sites
;; before applying the checked source-program range and positivity proofs.
(local (defthmd s03-the-literal-iterative-sites-read-their-numerical-operands-from-the-prefix
  (let* ((insn (m5d-literal-site-decode pc i j k ell pos))
         (tx (tp-transaction insn ram rom tape)))
    (and (implies (member-equal pc '(5 62 93))
           (equal (cadar (cadr tx)) (tp-read '(:den) ram rom tape)))
         (implies (member-equal pc '(8 65 96))
           (equal (cadadr (cadr tx)) (tp-read '(:den) ram rom tape)))
         (implies (and (equal pc 52) (natp i))
           (equal (cadadr (cadr tx)) (tp-read (list :sum (floor i 8)) ram rom tape)))
         (implies (equal pc 82)
           (equal (cadadr (cadr tx)) (tp-read '(:a) ram rom tape)))))
  :hints (("Goal"
           :cases ((equal pc 5) (equal pc 62) (equal pc 93) (equal pc 8)
                   (equal pc 65) (equal pc 96) (equal pc 52) (equal pc 82))
           :in-theory (e/d (m5d-literal-site-decode m5d-loop-bindings m5d-source-block m5d-within-block
                            m5d-layout m5d-region-blocks m5d-local-blocks m5d-source-region
                            tp-layer tp-head tp-rms tp-project tp-attend tp-rope tp-block
                            tp-transaction tp-args tp-address tp-index tp-indices tp-get)
                           (tp-value tp-root-iter floor))
           :do-not-induct t))))

(defthmd s03-the-fresh-numerical-prefix-has-an-in-range-radicand-or-positive-memory-divisor
  (let* ((rom (stories260k-fixed-rom))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)))
    (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
      (and (implies (member-equal pc '(5 62 93))
             (unsigned-byte-p 45 (cadar (cadr tx))))
           (implies (member-equal pc '(8 52 65 82 96))
             (posp (cadadr (cadr tx)))))))
  :hints (("Goal"
           :use (s03-the-numerical-iterative-sites-use-the-fitted-root-and-divider-coordinates
                 s03-an-attention-divider-coordinate-selects-one-of-eight-heads
                 (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction
                            (rom (stories260k-fixed-rom)))
                 (:instance s03-the-literal-iterative-sites-read-their-numerical-operands-from-the-prefix
                            (rom (stories260k-fixed-rom))
                            (ram (m5d-computational-prefix-at-site
                                  pc (m5d-pc-index pc ell pos i j k) ell pos (stories260k-fixed-rom) tape)))
                 m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock
                 (:instance m5d-original-reached-rms-divider-gets-a-strictly-positive-denominator
                            (index (m5d-pc-index pc ell pos i j k)))
                 (:instance m5d-original-reached-attention-divider-gets-a-strictly-positive-denominator
                            (index (m5d-pc-index pc ell pos i j k)) (h (floor i 8)))
                 m5d-original-reached-swiglu-divider-gets-a-strictly-positive-denominator)
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
