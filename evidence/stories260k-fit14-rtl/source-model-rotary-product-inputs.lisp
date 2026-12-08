(in-package "ACL2")

(include-book "source-reached-rotary-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "stage-47/reference-fitted-scalar-rotary/reference-fitted-scalar-rotary" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Bound the actual query or key pair at the current reference instruction.
; Then check those operands against the source storage and multiplier widths.

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-rotary-row-entry
  s14-rope-pair-prefix s14-reset-layer-entry s14-m1-layer-state
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))

(defund s260-rotary-program-counter (src off)
  (+ (if (equal src :q) 22 30) off))

(local
 (defthmd s260-rotary-program-layout
  (let ((pc (s260-rotary-program-counter src off)))
    (implies (and (member-eq src '(:q :k)) (natp off) (< off 8))
      (and (equal (m5d-source-block pc ell pos)
                  (car (tp-rope src (s14-rope-pair-count src) ell pos)))
           (equal (m5d-pc-index pc ell pos i 0 0) (+ (* 8 i) off))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (take (s14-rope-start-block src) (tp-layer ell pos))))))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3)
            (equal off 4) (equal off 5) (equal off 6) (equal off 7))
    :in-theory (enable s260-rotary-program-counter s14-rope-start-block s14-rope-pair-count
                       m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
                       m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                       m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project
                       tp-rope tp-attend tp-block nth nthcdr)
    :do-not-induct t))))

(local
 (defthm s260-rotary-live-coordinates
  (implies (and (member-eq src '(:q :k)) (natp off) (< off 8)
                (m5d-live-coordinate-p (s260-rotary-program-counter src off) age i j k ell pos limit))
    (and (natp i) (< i (s14-rope-pair-count src)) (equal j 0) (equal k 0)
         (natp ell) (natp pos)))
  :rule-classes nil
  :hints (("Goal" :use (s260-rotary-program-layout)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                     s260-rotary-program-counter tp-rope tp-block)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd s260-rotary-site-is-the-reached-row-prefix
  (let* ((rom (stories260k-fixed-rom))
         (pc (s260-rotary-program-counter src off))
         (entry (s14-reset-layer-entry pos ell rom tape))
         (row (s14-rotary-row-entry src i ell pos entry rom tape)))
    (implies (and (member-eq src '(:q :k)) (natp off) (< off 8) (natp i) (natp pos))
      (equal (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i 0 0) ell pos rom tape)
             (s14-rope-pair-prefix off src i pos row rom tape))))
  :hints (("Goal"
    :use (s260-rotary-program-layout
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (pc (s260-rotary-program-counter src off)) (index (m5d-pc-index (s260-rotary-program-counter src off) ell pos i 0 0))
            (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 8 i)) (m off) (i 0)
            (block (car (tp-rope src (s14-rope-pair-count src) ell pos)))
            (ram (s14-m1-layer-state (s14-rope-start-block src) ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-rope-pair-prefix-is-the-actual-m1-order
            (n off) (pairs (s14-rope-pair-count src))
            (ram (s14-rotary-row-entry src i ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (s260-rotary-program-counter s14-rotary-row-entry s14-m1-layer-state)
                    (m5d-pc-index m5d-layout take s14-rope-start-block s14-rope-pair-count))
    :do-not-induct t))))
(defthmd s260-the-rotary-coefficient-is-independent-of-scratch
 (equal (tp-read (list :rom kind 0 pos (mod i 4)) ram rom tape)
        (s14-rotary-word kind pos i rom))
 :hints (("Goal" :in-theory (enable s14-rotary-word tp-read))))
(defthmd s260-the-first-four-rotary-slots-preserve-the-pair-and-prepare-the-two-products
 (let* ((even (list src (* 2 i))) (odd (list src (+ 1 (* 2 i)))) (rom (stories260k-fixed-rom))
        (x (tp-read even row rom tape))
        (cosine (s14-rotary-word :cos pos i rom)) (sine (s14-rotary-word :sin pos i rom))
        (before (s14-rope-pair-prefix off src i pos row rom tape)))
    (implies (and (member-equal src '(:q :k)) (natp i) (natp off) (< off 4))
     (and (equal (tp-read even before rom tape) x)
          (equal (tp-read odd before rom tape) (tp-read odd row rom tape))
          (implies (member-equal off '(1 3))
             (equal (tp-read '(:a) before rom tape) (s14-m1-op :mul x (if (equal off 1) cosine sine) 0))))))
 :hints (("Goal" :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3))
   :do-not '(preprocess)
   :expand ((s14-rope-pair-prefix 0 src i pos row (stories260k-fixed-rom) tape)
            (s14-rope-pair-prefix 1 src i pos row (stories260k-fixed-rom) tape)
            (s14-rope-pair-prefix 2 src i pos row (stories260k-fixed-rom) tape)
            (s14-rope-pair-prefix 3 src i pos row (stories260k-fixed-rom) tape))
   :in-theory (e/d (s14-rope-step s260-the-rotary-coefficient-is-independent-of-scratch s14-m1-op tp-value s14-rom-read-ignores-any-m1-write m5d-read-a-scalar-after-an-original-write
                     s14-read-an-indexed-bank-survives-different-bank-write)
                   (s14-rotary-word tp-read tp-write round mod floor s14-rope-pair-prefix)) :do-not-induct t)))

(defthmd s260-reached-rotary-product-has-a16-pair-and-signed32-running-product
  (let* ((rom (stories260k-fixed-rom))
         (pc (s260-rotary-program-counter src off))
         (prefix (m5d-computational-prefix-at-site
                  pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
    (implies (and (member-eq src '(:q :k)) (natp off) (< off 4)
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
             (and (signed-byte-p 16 (tp-read (list src (* 2 i)) prefix rom tape))
                  (signed-byte-p 16 (tp-read (list src (+ 1 (* 2 i))) prefix rom tape))
                  (implies (member-equal off '(1 3))
                           (signed-byte-p 32 (tp-read '(:a) prefix rom tape))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-rotary-live-coordinates
                 s260-rotary-site-is-the-reached-row-prefix
                 (:instance s260-the-first-four-rotary-slots-preserve-the-pair-and-prepare-the-two-products
                  (row (s14-rotary-row-entry src i ell pos
                           (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                           (stories260k-fixed-rom) tape)))
                 (:instance s14-reached-rotary-row-reads-the-two-a16-projection-values
                  (rom (stories260k-fixed-rom))
                  (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)))
                 (:instance s14-real-trained-rotary-mults-and-accumulations-fit-the-actual-pair-before-rounding
                  (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(member-equal (:e equal) (:e natp) (:e <))
                                     (theory 'minimal-theory)))))

(defthmd sv::s260-rotary-products-use-two-16-bit-words-and-an-optional-accumulator
  (b* ((src (if (< pc 30) :q :k))
       (off (- pc (if (< pc 30) 22 30)))
       (rom (acl2::stories260k-fixed-rom))
       (tx (sv::s260-model-transaction-at-source-site pc i j k ell pos ram rom tape))
       (even (list src (* 2 i))) (odd (list src (+ 1 (* 2 i))))
       (acc '(:a))
       (key (list :rom (if (member-equal off '(0 3)) :cos :sin) 0 pos (mod i 4))))
    (implies (and (sv::s260-rotary-product-site-p pc) (natp i) (natp pos))
             (and (equal (car tx) (case off (1 :msub) (3 :mac) (otherwise :mul)))
                  (equal (cadr tx)
                   (if (member-equal off '(0 2))
                       (list (list even (acl2::tp-read even ram rom tape))
                             (list key (acl2::tp-read key ram rom tape)))
                     (list (list acc (acl2::tp-read acc ram rom tape))
                           (list odd (acl2::tp-read odd ram rom tape))
                           (list key (acl2::tp-read key ram rom tape))))))))
  :hints (("Goal" :cases ((equal pc 22) (equal pc 23) (equal pc 24) (equal pc 25) (equal pc 30) (equal pc 31) (equal pc 32) (equal pc 33))
           :in-theory (union-theories
            '(sv::s260-rotary-product-site-p member-equal eq
              sv::s260-model-transaction-at-source-site sv::s260-reference-index-env
              acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices
              acl2::tp-index acl2::tp-get assoc-equal pairlis$ endp atom natp nfix ifix
              (:e sv::s260-address-instruction) (:e equal) (:e <) (:e car) (:e cdr)
              (:e consp) (:e binary-+) (:e unary--) (:e integerp) (:e len) car-cons cdr-cons)
            (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd sv::s260-rotary-multiplier-bank-widths
  (let ((off (- pc (if (< pc 30) 22 30))))
    (implies (sv::s260-rotary-product-site-p pc)
             (and (sv::s260-rotary-product-site-p pc)
                  (equal (sv::s260-rotary-argument-position pc) (if (member-equal off '(0 2)) 1 2))
                  (sv::s260-stored-argument-position-p pc 0)
                  (equal (sv::s260-stored-operand-width (car (sv::s260-source-operand-template pc 0)))
                         (if (member-equal off '(0 2)) 40 64))
                  (implies (member-equal off '(1 3))
                    (and (sv::s260-stored-argument-position-p pc 1)
                         (equal (sv::s260-stored-operand-width (car (sv::s260-source-operand-template pc 1))) 40))))))
  :hints (("Goal" :cases ((equal pc 22) (equal pc 23) (equal pc 24) (equal pc 25) (equal pc 30) (equal pc 31) (equal pc 32) (equal pc 33))
           :in-theory (union-theories '(acl2::s260-rotary-program-counter sv::s260-rotary-product-site-p
                member-equal (:e binary-+) (:e equal) (:e consp) (:e car) (:e natp) (:e <) (:e unary--)
                (:e sv::s260-rotary-argument-position) (:e sv::s260-source-operand-template)
                (:e sv::s260-stored-argument-position-p) (:e sv::s260-stored-operand-width))
               (theory 'minimal-theory)))))

(defund sv::s260-rotary-scratch-inputs-p (pc tx)
  (b* ((args (cadr tx)))
    (and (sv::s260-rotary-product-site-p pc) (sv::s260-product-transaction-p tx)
         (equal (sv::s260-rotary-argument-position pc) (if (eq (car tx) :mul) 1 2))
         (sv::s260-exact-argument-position-p pc 0 (nth 0 args))
         (or (eq (car tx) :mul) (sv::s260-exact-argument-position-p pc 1 (nth 1 args))))))

(defthmd sv::s260-rotary-transaction-arguments-fit-the-general-multiplier
  (b* ((src (if (< pc 30) :q :k))
       (off (- pc (if (< pc 30) 22 30)))
       (rom (acl2::stories260k-fixed-rom))
       (tx (sv::s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
    (implies (and (sv::s260-rotary-product-site-p pc) (natp i) (natp pos)
                  (signed-byte-p 16 (acl2::tp-read (list src (* 2 i)) ram rom tape))
                  (signed-byte-p 16 (acl2::tp-read (list src (+ 1 (* 2 i))) ram rom tape))
                  (implies (member-equal off '(1 3))
                           (signed-byte-p 32 (acl2::tp-read '(:a) ram rom tape))))
             (and (sv::s260-rotary-scratch-inputs-p pc tx) (sv::s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((equal pc 22) (equal pc 23) (equal pc 24) (equal pc 25)
                   (equal pc 30) (equal pc 31) (equal pc 32) (equal pc 33))
           :use (sv::s260-rotary-products-use-two-16-bit-words-and-an-optional-accumulator
                 sv::s260-rotary-multiplier-bank-widths
                 (:instance acl2::s14-trained-rotary-reads-fit-signed16 (acl2::pos pos) (acl2::i i)))
           :in-theory (union-theories
                       '(sv::s260-rotary-product-site-p member-equal eq
                         sv::s260-rotary-scratch-inputs-p sv::s260-product-transaction-p
                         sv::s260-exact-argument-position-p sv::s260-product-input-widths-p
                         sv::s260-product-code sv::s260-product-argument sv::s260-transaction-trained-product sv::s14-b
                         sv::s260-product-legal acl2::s260-the-rotary-coefficient-is-independent-of-scratch
                         sv::s260-rotary-argument-position (:e sv::s14-op-code) signed-byte-p integer-range-p
                         nth (:e zp) (:e <) (:e binary-+) (:e unary--) (:e equal) (:e expt)
                         (:e bitp) (:e integerp) (:e consp) car-cons cdr-cons)
                       (theory 'minimal-theory)))))

(defthmd sv::s260-rotary-cursor-indices-are-natural
  (implies (sv::s14-progress-domain q)
           (and (natp (nth 4 q)) (natp (nth 8 q))))
  :hints (("Goal" :in-theory (union-theories
    '(sv::s14-progress-domain sv::s260-progress-vector-fields unsigned-byte-p integer-range-p natp (:e expt))
    (theory 'minimal-theory)))))

(defthmd sv::s260-live-rotary-product-inputs-have-the-storage-and-multiplier-widths
  (b* ((pc (nth 2 q)) (tx (sv::s260-trained-coordinate-transaction q tape)))
    (implies (and (sv::s14-progress-domain q) (sv::s260-rotary-product-site-p pc))
             (and (sv::s260-rotary-scratch-inputs-p pc tx) (sv::s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance sv::s260-source-legal-registers-identify-live-coordinates (sv::q q))
                 (:instance sv::s260-rotary-cursor-indices-are-natural (sv::q q))
                 (:instance acl2::s260-reached-rotary-product-has-a16-pair-and-signed32-running-product
                   (acl2::src (if (< (nth 2 q) 30) :q :k))
                   (acl2::off (- (nth 2 q) (if (< (nth 2 q) 30) 22 30)))
                   (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q))
                   (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)) (acl2::tape tape))
                 (:instance sv::s260-rotary-transaction-arguments-fit-the-general-multiplier
                   (pc (nth 2 q))
                   (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q))
                   (ram (sv::s260-trained-prefix-ram
                         (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape))))
           :cases ((equal (nth 2 q) 22) (equal (nth 2 q) 23) (equal (nth 2 q) 24)
                   (equal (nth 2 q) 25) (equal (nth 2 q) 30) (equal (nth 2 q) 31)
                   (equal (nth 2 q) 32) (equal (nth 2 q) 33))
           :in-theory (union-theories
                       '(sv::s260-trained-coordinate-transaction sv::s260-trained-prefix-ram
                         acl2::s260-rotary-program-counter sv::s260-rotary-product-site-p
                         sv::s260-trained-tensors-are-the-original-trained-rom member-equal
                         (:e <) (:e binary-+) (:e unary--) (:e natp) (:e equal))
                       (theory 'minimal-theory))
           :do-not-induct t)))
