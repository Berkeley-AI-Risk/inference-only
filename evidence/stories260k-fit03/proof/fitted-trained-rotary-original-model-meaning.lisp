; Identify the physical rotated pair with the two original rotary blocks of the fixed-point layer program.
(in-package "SV")
(include-book "fitted-trained-rotary-frame-through-cache-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(include-book "reached-products" :dir :fit14-health :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "centaur/bitops/signed-byte-p" :dir :system))
(local (defthmd ts-rmodel-product-bound
 (implies (and (signed-byte-p 16 x) (signed-byte-p 16 y)) (signed-byte-p 32 (* x y)))
 :hints (("Goal" :in-theory (union-theories '(bitops::basic-signed-byte-p-of-* (:e natp) (:e binary-*) (:e unary-/) (:e equal))
       (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-rmodel-two-products
 (let ((m (logext 32 m)) (n (logext 32 n)))
    (equal (logext 64 (ts-ri-accumulate (if odd :add :sub) (ts-ri-accumulate :mul 0 (loghead 64 m)) (loghead 64 n)))
           (if odd (+ m n) (- m n)))) :rule-classes nil))
(local (fgl::def-fgl-thm ts-rmodel-signed-physical-cell
 (let ((x (logext 16 x))) (equal (logext 40 (loghead 40 x)) x)) :rule-classes nil))
(local (defthmd ts-rmodel-width (unsigned-byte-p 64 (ts-ri-accumulate op a product))
 :hints (("Goal" :in-theory (enable ts-ri-accumulate)))))
(local (defthmd ts-rmodel-original-numerator
 (let ((word (ts-rpair-dividend odd (loghead 40 x) (loghead 40 y) sine cosine)))
 (implies (and (signed-byte-p 16 x) (signed-byte-p 16 y) (signed-byte-p 16 sine) (signed-byte-p 16 cosine))
    (and (unsigned-byte-p 64 word)
         (equal (logext 64 word) (if odd (+ (* x sine) (* y cosine)) (- (* x cosine) (* y sine)))))))
 :hints (("Goal" :use ((:instance ts-rmodel-signed-physical-cell) (:instance ts-rmodel-signed-physical-cell (x y))
       (:instance ts-rmodel-product-bound (y sine)) (:instance ts-rmodel-product-bound (y cosine))
       (:instance ts-rmodel-product-bound (x y) (y sine)) (:instance ts-rmodel-product-bound (x y) (y cosine))
       (:instance ts-rmodel-two-products (m (* x (if odd sine cosine))) (n (* y (if odd cosine sine)))))
    :cases (odd)
    :in-theory (union-theories '(ts-rpair-dividend ts-rpair-product ts-rmodel-width acl2::logext-identity (:t ts-ri-accumulate) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rmodel-clip-width
 (implies (integerp z) (signed-byte-p 16 (max -32768 (min 32767 z))))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p min max)))))
(local (defthmd ts-rmodel-clip-field
 (implies (signed-byte-p 16 x) (equal (logext 16 (loghead 16 x)) x))
 :hints (("Goal" :in-theory (enable acl2::logext-identity)))))
(local (defthmd ts-rmodel-saturation
 (equal (ts-rpair-saturated-word word) (loghead 40 (max -32768 (min 32767 (logext 64 word)))))
 :hints (("Goal" :use ((:instance ts-rmodel-clip-width (z (logext 64 word)))
       (:instance ts-rmodel-clip-field (x (max -32768 (min 32767 (logext 64 word))))))
    :in-theory (union-theories '(ts-rpair-saturated-word ts-norm-reference-word acl2::tp-value nth car-cons cdr-cons
           (:t logext) (:e zp) (:e endp) (:e consp) (:e car) (:e cdr) (:e equal) (:e binary-+)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rmodel-quotient
 (implies (unsigned-byte-p 64 x) (equal (logext 64 (s14-div-result-word x 16384)) (round (logext 64 x) 16384)))
 :hints (("Goal" :use ((:instance s14-divider-64-digits-equal-the-pilot-reference (d 16384)))
  :in-theory (union-theories '(acl2::tp-value nth car-cons cdr-cons (:e max) (:e binary-+) (:e zp) (:e endp) (:e posp) (:e unsigned-byte-p)
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rmodel-the-physical-pair-formula-is-the-original-reference-rotation
 (let ((pair (acl2::s14-rotated-pair x y cosine sine)))
 (implies (and (signed-byte-p 16 x) (signed-byte-p 16 y) (signed-byte-p 16 sine) (signed-byte-p 16 cosine))
     (equal (ts-rpair-result odd (loghead 40 x) (loghead 40 y) sine cosine)
            (loghead 40 (if odd (cadr pair) (car pair))))))
 :hints (("Goal" :use (ts-rmodel-original-numerator (:instance ts-rmodel-quotient (x (ts-rpair-dividend odd (loghead 40 x) (loghead 40 y) sine cosine))))
   :cases (odd)
   :in-theory (union-theories '(ts-rpair-result ts-rmodel-saturation acl2::s14-rotated-pair acl2::s14-rope-combinations acl2::s14-saturated-ratio
       acl2::s14-m1-op acl2::tp-value nth car-cons cdr-cons (:e max) (:e binary-+) (:e zp) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rmodel-low-two-bits
 (implies (natp row) (equal (loghead 2 row) (mod row 4)))
 :hints (("Goal" :in-theory (enable loghead acl2::imod natp)))))
(local (defthmd ts-rmodel-coefficient
 (implies (natp row)
   (equal (ts-rpair-coefficient sine pos row ram tape)
          (acl2::s14-rotary-word (if sine :sin :cos) pos row (acl2::stories260k-fixed-rom))))
 :hints (("Goal" :in-theory (union-theories '(ts-rpair-coefficient ts-rmodel-low-two-bits acl2::s14-rotary-word acl2::tp-read nth car-cons cdr-cons
     (:e zp) (:e endp) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-rmodel-read (bank index model-ram tape)
 (acl2::tp-read (list bank index) model-ram (acl2::stories260k-fixed-rom) tape))
(local (defthmd ts-rmodel-original-word-is-signed
 (implies (and (member-equal bank '(:q :k)) (natp i) (< i (* 2 (acl2::s14-rope-pair-count bank))) (natp ell))
   (signed-byte-p 16 (ts-rmodel-read bank i (ts-fj-layer-state 13 ell pos ram tape) tape)))
 :hints (("Goal" :use ((:instance acl2::s14-original-q-and-k-at-each-rotary-entry-are-the-saturated-projection-words
       (acl2::src bank) (acl2::i i) (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape) (acl2::rom (acl2::stories260k-fixed-rom)))
       (:instance acl2::s14-q-rotation-preserves-the-k-source-vector (acl2::i i) (acl2::ell ell) (acl2::pos pos) (acl2::ram ram)
          (acl2::tape tape) (acl2::rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(ts-rmodel-read ts-fj-layer-state acl2::s14-rope-start-block member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rmodel-single-block
 (let* ((p (acl2::tp-rope bank pairs ell pos)) (b (car p)))
  (equal (acl2::tp-run-plan p model-ram rom tape) (acl2::tp-run-block (acl2::tp-count b) b model-ram rom tape)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-rope acl2::tp-run-plan car-cons cdr-cons endp (:e car) (:e cdr) (:e consp) (:e endp)) (theory 'minimal-theory))))))
(local (defthmd ts-rmodel-rotation-plan
 (let* ((rom (acl2::stories260k-fixed-rom)) (in (ts-fj-layer-state (acl2::s14-rope-start-block bank) ell pos ram tape))
        (block (car (acl2::tp-rope bank (acl2::s14-rope-pair-count bank) ell pos))))
 (implies (member-equal bank '(:q :k))
   (equal (ts-fj-layer-state (if (eq bank :q) 14 15) ell pos ram tape)
          (acl2::tp-run-block (acl2::tp-count block) block in rom tape))))
 :hints (("Goal" :in-theory (union-theories '(ts-fj-layer-state acl2::s14-m1-layer-state acl2::s14-rope-start-block acl2::s14-rope-pair-count
      acl2::s14-q-and-k-rotations-are-layer-blocks-13-and-14 acl2::s14-splitting-a-reference-plan-preserves-execution
      ts-rmodel-single-block member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rmodel-quiet-bank
 (implies (and (member-equal src '(:q :k)) (member-equal bank '(:q :k :v :x :n)) (not (equal src bank)))
   (acl2::s14-plan-does-not-write-bank (acl2::tp-rope src pairs ell pos) bank))
 :hints (("Goal" :in-theory (enable acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank acl2::tp-rope acl2::tp-block member-equal)))))
(local (defthmd ts-rmodel-other-bank
 (let* ((block (car (acl2::tp-rope src pairs ell pos))) (rom (acl2::stories260k-fixed-rom)))
 (implies (and (member-equal src '(:q :k)) (member-equal bank '(:q :k :v :x :n)) (not (equal src bank)))
    (equal (ts-rmodel-read bank i (acl2::tp-run-block (acl2::tp-count block) block model-ram rom tape) tape)
           (ts-rmodel-read bank i model-ram tape))))
 :hints (("Goal" :use (ts-rmodel-quiet-bank
    (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan (acl2::addr (list bank i)) (acl2::plan (acl2::tp-rope src pairs ell pos))
      (acl2::ram model-ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-rmodel-read ts-rmodel-single-block member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal) (:e member-equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rmodel-after-key
 (implies (member-equal bank '(:q :v :x :n))
    (equal (ts-rmodel-read bank i (ts-fj-layer-state 15 ell pos ram tape) tape)
           (ts-rmodel-read bank i (ts-fj-layer-state 14 ell pos ram tape) tape)))
 :hints (("Goal" :use ((:instance ts-rmodel-rotation-plan (bank :k))
       (:instance ts-rmodel-other-bank (src :k) (pairs 16) (model-ram (ts-fj-layer-state 14 ell pos ram tape))))
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e member-equal)
         (:e acl2::s14-rope-pair-count) (:e acl2::s14-rope-start-block)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rmodel-q-preserves-k
 (equal (ts-rmodel-read :k i (ts-fj-layer-state 14 ell pos ram tape) tape) (ts-rmodel-read :k i (ts-fj-layer-state 13 ell pos ram tape) tape))
 :hints (("Goal" :use ((:instance acl2::s14-q-rotation-preserves-the-k-source-vector (acl2::i i) (acl2::ell ell) (acl2::pos pos)
      (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
      :in-theory (union-theories '(ts-rmodel-read ts-fj-layer-state) (theory 'minimal-theory))))))
(local (defthmd ts-rmodel-bank-start
 (implies (member-equal bank '(:q :k))
 (equal (ts-rmodel-read bank i (ts-fj-layer-state (acl2::s14-rope-start-block bank) ell pos ram tape) tape)
        (ts-rmodel-read bank i (ts-fj-layer-state 13 ell pos ram tape) tape)))
 :hints (("Goal" :in-theory (union-theories '(ts-rmodel-q-preserves-k acl2::s14-rope-start-block member-equal car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rmodel-bank-stop
 (implies (member-equal bank '(:q :k))
 (equal (ts-rmodel-read bank i (ts-fj-layer-state (if (eq bank :q) 14 15) ell pos ram tape) tape)
        (ts-rmodel-read bank i (ts-fj-layer-state 15 ell pos ram tape) tape)))
 :hints (("Goal" :use (ts-rmodel-after-key) :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
    (theory 'minimal-theory))))))
(defun ts-rmodel-start-pair (bank row ell pos ram tape)
 (let ((start (ts-fj-layer-state 13 ell pos ram tape)) (rom (acl2::stories260k-fixed-rom)))
  (acl2::s14-rotated-pair (ts-rmodel-read bank (* 2 row) start tape) (ts-rmodel-read bank (+ 1 (* 2 row)) start tape)
          (acl2::s14-rotary-word :cos pos row rom) (acl2::s14-rotary-word :sin pos row rom))))
(local (defthmd ts-rmodel-real-bank
 (let* ((n (acl2::s14-rope-start-block bank)) (in (ts-fj-layer-state n ell pos ram tape)) (rom (acl2::stories260k-fixed-rom))
        (actual (acl2::s14-rotary-source-pair bank row pos in rom tape)))
 (implies (member-equal bank '(:q :k)) (equal actual (ts-rmodel-start-pair bank row ell pos ram tape))))
 :hints (("Goal" :use ((:instance ts-rmodel-bank-start (i (* 2 row))) (:instance ts-rmodel-bank-start (i (+ 1 (* 2 row)))))
    :in-theory (union-theories '(ts-rmodel-start-pair acl2::s14-rotary-source-pair ts-rmodel-read) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rmodel-both-original-rope-blocks-give-the-two-rotated-elements-at-layer-block-15
 (let ((out (ts-fj-layer-state 15 ell pos ram tape)) (pair (ts-rmodel-start-pair bank row ell pos ram tape)))
 (implies (and (member-equal bank '(:q :k)) (natp row) (< row (acl2::s14-rope-pair-count bank)) (natp pos))
    (and (equal (ts-rmodel-read bank (* 2 row) out tape) (car pair))
         (equal (ts-rmodel-read bank (+ 1 (* 2 row)) out tape) (cadr pair)))))
 :hints (("Goal" :use (ts-rmodel-real-bank ts-rmodel-rotation-plan
      (:instance ts-rmodel-bank-stop (i (* 2 row))) (:instance ts-rmodel-bank-stop (i (+ 1 (* 2 row))))
      (:instance acl2::s14-real-rope-block-produces-a16-pairs-for-both-query-and-key (acl2::src bank) (acl2::r row) (acl2::pairs (acl2::s14-rope-pair-count bank))
        (acl2::ell ell) (acl2::pos pos) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)
        (acl2::ram (ts-fj-layer-state (acl2::s14-rope-start-block bank) ell pos ram tape))))
     :in-theory (union-theories '(ts-rmodel-read acl2::s14-rope-pair-count member-equal car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e consp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
