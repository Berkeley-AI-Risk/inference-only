(in-package "SV")

(include-book "rms-shift"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/logops-definitions" :dir :system))

(local (defthm fq468-loghead-top-bit
  (implies (and (posp n) (integerp x))
           (equal (loghead n x)
                  (+ (loghead (1- n) x)
                     (if (logbitp (1- n) x) (expt 2 (1- n)) 0))))
  :hints (("Goal"
           :use ((:instance bitops::loghead-of-logapp-2
                    (acl2::n n) (size (1- n)) (i x) (j (logtail (1- n) x))))
           :in-theory (e/d (logapp acl2::expt2 logbit)
                           (bitops::loghead-of-logapp-2))))))

(local (defthm fq468-rne-remainder
  (implies (and (natp x) (posp n))
           (equal (- x (* (floor x (expt 2 n)) (expt 2 n))) (loghead n x)))
  :hints (("Goal" :use ((:instance bitops::mod-to-loghead (i x) (acl2::n n)))
           :in-theory (enable mod bitops::expt-2-is-ash)))))

(local (defthm fq468-floor-power-of-two
  (implies (and (natp x) (posp n))
           (equal (floor x (expt 2 n)) (logtail n x)))
  :hints (("Goal" :use ((:instance bitops::floor-to-logtail (i x) (acl2::n n)))
           :in-theory (enable bitops::expt-2-is-ash)))))

(local (defthm fq468-expt-split
  (implies (posp n)
           (equal (expt 2 n) (* 2 (expt 2 (1- n)))))
  :rule-classes nil
  :hints (("Goal" :expand ((expt 2 n))))))

(local (defthm fq468-oddp-is-low-bit
  (implies (integerp x)
           (equal (oddp x) (logbitp 0 x)))
  :hints (("Goal" :use ((:instance bitops::floor-to-logtail (i x) (acl2::n 0)))
           :in-theory (enable logbitp evenp oddp)))))

(local (defthm fq468-round-up-matches-arithmetic
  (implies (and (posp amount) (natp magnitude))
           (equal (or (> (* 2 (loghead amount magnitude)) (expt 2 amount))
                      (and (= (* 2 (loghead amount magnitude)) (expt 2 amount))
                           (oddp (logtail amount magnitude))))
                  (and (logbitp (1- amount) magnitude)
                       (or (not (equal (loghead (1- amount) magnitude) 0))
                           (logbitp 0 (logtail amount magnitude))))))
  :hints (("Goal"
           :use ((:instance fq468-expt-split (n amount))
                 (:instance acl2::loghead-upper-bound
                   (size (1- amount)) (i magnitude)))
           :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm fq468-rne-right-matches-model-rounding
  (implies (and (integerp value) (posp amount))
           (equal (fq468-rne-right value amount)
                  (acl2::ssv-rne-div value (expt 2 amount))))
  :hints (("Goal"
           :use ((:instance fq468-rne-remainder (x (abs value)) (n amount))
                 (:instance fq468-round-up-matches-arithmetic (magnitude (abs value))))
           :in-theory (e/d (fq468-rne-right acl2::ssv-rne-div)
                           (fq468-rne-remainder fq468-loghead-top-bit fq468-oddp-is-low-bit
                            bitops::logbitp-of-logtail fq468-round-up-matches-arithmetic distributivity))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-rne-right-at-zero
  (implies (integerp value)
           (equal (fq468-rne-right value 0) value))
  :hints (("Goal" :in-theory (enable fq468-rne-right)))))

(defthm fq468-fault-free-shift-is-the-model-shift-encoding
  (implies (and (integerp value) (integerp amount)
                (not (fq468-shift-fault value amount)))
           (equal (fq468-shift-word value amount)
                  (loghead 64 (acl2::ssv-rne-shift value amount))))
  :hints (("Goal" :use (fq468-rne-right-matches-model-rounding fq468-rne-right-at-zero
                       (:instance bitops::ash-is-expt-*-x (x value) (acl2::n (- amount))))
           :cases ((< amount 0) (equal amount 0) (> amount 62))
           :in-theory (union-theories
                       '(fq468-shift-word acl2::ssv-rne-shift
                         (:compound-recognizer acl2::natp-compound-recognizer)
                         (:compound-recognizer acl2::posp-compound-recognizer)
                         (:rewrite acl2::ifix-when-integerp)
                         (:executable-counterpart binary-*)
                         (:executable-counterpart unary--)
                         (:executable-counterpart <)
                         (:executable-counterpart equal))
                       (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
