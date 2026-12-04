(in-package "ACL2")
(include-book "swiglu-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-read-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom))))
(defthmd s14-swiglu-abs-selects-an-admissible-trained-probability
 (implies (integerp g) (s14-probability-p (s14-swiglu-exp g ram (stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance s14-m1-fixed-exp-read-is-positive-at-every-legal-index
                  (i (max 0 (min 4096 (s14-m1-op :abs g 0 0))))))
     :in-theory (e/d (s14-probability-p s14-integer-between s14-swiglu-exp s14-m1-op tp-value posp) (tp-read))
     :do-not-induct t)))
(defthm s14-every-trained-swiglu-divisor-is-positive-from-arbitrary-ram
 (implies (and (natp i) (< i 172))
   (let* ((rom (stories260k-fixed-rom)) (bl (s14-swiglu-block ell pos))
          (pre (s14-reference-span 7 (* 9 i) bl ram rom tape)) (den (tp-read '(:a) pre rom tape)))
      (and (s14-integer-between den 274877907200 549755813888) (posp den) (signed-byte-p 41 den))))
 :hints (("Goal"
   :use ((:instance s14-real-swiglu-row-carries-exact-numerator-and-denominator (rom (stories260k-fixed-rom)))
         (:instance s14-swiglu-abs-selects-an-admissible-trained-probability
                      (g (tp-read (list :gate i) ram (stories260k-fixed-rom) tape))))
   :in-theory (e/d (s14-swiglu-den s14-m1-op tp-value s14-integer-between s14-probability-p
                   posp signed-byte-p integer-range-p)
                (tp-read s14-reference-span s14-swiglu-block s14-swiglu-exp s14-swiglu-num s14-complete-swiglu-value))
   :do-not-induct t)) :rule-classes nil)
(defthm s14-real-trained-swiglu-gate-and-up-are-safe-through-div-and-sat
 (let* ((rom (stories260k-fixed-rom)) (bl (s14-swiglu-block ell pos))
        (g (tp-read (list :gate i) ram rom tape)) (u (tp-read (list :up i) ram rom tape))
        (pre (s14-reference-span 7 (* 9 i) bl ram rom tape)) (out (s14-reference-span 9 (* 9 i) bl ram rom tape))
        (den (tp-read '(:a) pre rom tape)) (num (tp-read '(:b) pre rom tape)) (value (tp-read (list :gate i) out rom tape)))
 (implies (and (natp i) (< i 172) (signed-byte-p 16 g) (signed-byte-p 16 u))
     (and (signed-byte-p 62 num) (signed-byte-p 64 num) (posp den) (signed-byte-p 41 den)
          (equal value (s14-m1-op :sat (s14-m1-op :div num den 0) 0 0)) (signed-byte-p 16 value))))
 :hints (("Goal"
   :use ((:instance s14-real-swiglu-row-carries-exact-numerator-and-denominator (rom (stories260k-fixed-rom)))
         (:instance s14-swiglu-abs-selects-an-admissible-trained-probability
                      (g (tp-read (list :gate i) ram (stories260k-fixed-rom) tape)))
         (:instance s14-m1-swiglu-products-and-positive-divisor-fit
                    (gate (tp-read (list :gate i) ram (stories260k-fixed-rom) tape))
                    (up (tp-read (list :up i) ram (stories260k-fixed-rom) tape))
                    (e (s14-swiglu-exp (tp-read (list :gate i) ram (stories260k-fixed-rom) tape) ram (stories260k-fixed-rom) tape)))
         (:instance s14-m1-sat-producing-an-a16-value
           (value (s14-m1-op :div (tp-read '(:b) (s14-reference-span 7 (* 9 i) (s14-swiglu-block ell pos) ram (stories260k-fixed-rom) tape)
                                            (stories260k-fixed-rom) tape)
                                  (tp-read '(:a) (s14-reference-span 7 (* 9 i) (s14-swiglu-block ell pos) ram (stories260k-fixed-rom) tape)
                                            (stories260k-fixed-rom) tape) 0))))
   :in-theory (e/d (s14-swiglu-den s14-swiglu-num s14-complete-swiglu-value)
                (s14-swiglu-exp tp-read s14-reference-span s14-swiglu-block s14-m1-op signed-byte-p posp s14-probability-p))
   :do-not-induct t)) :rule-classes nil)
