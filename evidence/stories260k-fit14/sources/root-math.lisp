(in-package "SV")
(include-book "root-digit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "engine-math/first-value-numeric/ssv-spec-properties"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s14-root-correct-p (x root remn)
  (and (natp root) (natp remn) (equal (+ (* root root) remn) x)
       (<= remn (* 2 root))))
(local (defthm s14-root-place-keeps-radicand
  (implies (and (s14-root-correct-p x root remn) (unsigned-byte-p 2 digit))
    (let ((pair (s14-root-place root remn digit)))
      (s14-root-correct-p (+ (* 4 x) digit) (nth 1 pair) (nth 0 pair))))
  :hints (("Goal" :in-theory (enable s14-root-correct-p s14-root-place unsigned-byte-p integer-range-p)))
  :rule-classes nil))
(local (defthm s14-root-small-remainder
  (implies (and (s14-root-correct-p x root remn) (unsigned-byte-p 23 root))
           (unsigned-byte-p 24 remn))
  :hints (("Goal" :in-theory (enable s14-root-correct-p unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defun s14-root-invariant (i rad digits)
  (b* (((list shift remn root) digits))
    (and (equal shift (s14-root-shift i rad))
         (s14-root-correct-p (s14-root-prefix i rad) root remn)
         (unsigned-byte-p i root) (unsigned-byte-p 23 root)
         (unsigned-byte-p 24 remn))))
(local (defthm s14-root-push-uses-three-fields
 (equal (s14-root-push (list (car ds) (cadr ds) (caddr ds))) (s14-root-push ds))
 :hints (("Goal" :in-theory (e/d (s14-root-push nth) (acl2::rmq-sqrt-step ash loghead))))))
(local (defthm s14-first-three-fields
 (and (equal (nth 0 ds) (car ds)) (equal (nth 1 ds) (cadr ds))
      (equal (nth 2 ds) (caddr ds)))
 :hints (("Goal" :in-theory (enable nth)))))
(local (defthm s14-root-invariant-step
 (implies (and (natp i) (< i 23) (unsigned-byte-p 45 rad) (s14-root-invariant i rad ds))
          (s14-root-invariant (+ 1 i) rad (s14-root-push ds)))
 :hints (("Goal"
   :use ((:instance s14-root-generic-digit (root (nth 2 ds)) (remn (nth 1 ds)))
         (:instance s14-root-place-keeps-radicand (x (s14-root-prefix i rad))
                    (root (nth 2 ds)) (remn (nth 1 ds)) (digit (logtail 44 (nth 0 ds))))
         (:instance s14-root-small-remainder
                    (x (s14-root-prefix (+ 1 i) rad))
                    (root (nth 2 (s14-root-push ds))) (remn (nth 1 (s14-root-push ds)))))
   :in-theory (e/d (s14-root-invariant s14-root-digit-corresponds s14-first-three-fields)
      ((acl2::tau-system) nth s14-root-push s14-root-place s14-root-correct-p s14-root-prefix s14-root-shift
       unsigned-byte-p logtail (:e s14-root-push)))
   :do-not-induct t))
 :rule-classes nil))
(defthm s14-root-invariant-at-every-digit
 (implies (and (natp i) (<= i 23) (unsigned-byte-p 45 rad))
          (s14-root-invariant i rad (s14-root-digits i rad)))
 :hints (("Goal" :induct (s14-root-digits i rad)
           :in-theory (e/d (s14-root-digits)
             (s14-root-invariant s14-root-push unsigned-byte-p)))
         ("Subgoal *1/2" :use ((:instance s14-root-invariant-step (i (1- i))
                              (ds (s14-root-digits (1- i) rad)))))
         ("Subgoal *1/1" :in-theory (enable s14-root-invariant s14-root-shift s14-root-prefix
                                   s14-root-correct-p unsigned-byte-p integer-range-p)))
 :rule-classes nil)

(local (defthm s14-single-shift-is-power
 (implies (natp n) (equal (ash 1 n) (expt 2 n)))
 :hints (("Goal" :in-theory (enable ash floor)))))
(defthmd s14-pilot-root-scan-is-the-reference-scan
 (implies (and (natp n) (natp acc) (natp bits))
          (equal (acl2::tp-root-iter n bits acc) (acl2::ssv-isqrt-bits bits acc n)))
 :hints (("Goal" :induct (acl2::ssv-isqrt-bits bits acc n)
          :in-theory (e/d (acl2::ssv-isqrt-bits acl2::tp-root-iter) (ash expt)))))
(local (defthm s14-root-is-unique
 (implies (and (natp x) (s14-root-correct-p x root remn)
               (natp r) (<= (* r r) x) (< x (* (+ r 1) (+ r 1))))
          (equal root r))
 :hints (("Goal" :cases ((< r root) (< root r)) :in-theory (enable s14-root-correct-p)
          :nonlinearp t :do-not-induct t))
 :rule-classes nil))
(defthm s14-23-digits-equal-the-pilot-reference
 (implies (unsigned-byte-p 45 rad)
   (equal (nth 2 (s14-root-digits 23 rad))
          (acl2::tp-value :isqrt (list (list :immediate rad)))))
 :hints (("Goal"
  :use ((:instance s14-root-invariant-at-every-digit (i 23))
        (:instance acl2::ssv-isqrt-is-the-floor-square-root (acl2::n rad))
        (:instance s14-pilot-root-scan-is-the-reference-scan
                   (n rad) (acc 0) (bits (integer-length rad)))
        (:instance s14-root-is-unique (x rad) (root (nth 2 (s14-root-digits 23 rad)))
                   (remn (nth 1 (s14-root-digits 23 rad))) (r (acl2::ssv-isqrt rad))))
  :in-theory (e/d (acl2::tp-value acl2::ssv-isqrt s14-root-invariant s14-root-prefix
                    unsigned-byte-p integer-range-p)
                  (acl2::tp-root-iter s14-root-digits acl2::ssv-isqrt-bits s14-root-correct-p
                    integer-length (:e s14-root-digits)))
  :do-not-induct t))
 :rule-classes nil)
