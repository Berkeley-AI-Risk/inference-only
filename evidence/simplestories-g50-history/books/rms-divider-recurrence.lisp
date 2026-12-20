(in-package "SV")
(include-book "rms-divider-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-divider-math" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun bw-bit (sh) (loghead 1 (ash sh -63)))
(defun bw-next-shift (sh) (loghead 64 (ash sh 1)))
(defun bw-shift-at (i mag) (loghead 64 (ash mag (+ 36 i))))
(defun bw-prefix (i mag) (ash mag (- i 28)))
(defun bw-last-pair (n sh q r d)
 (if (zp n) (cons q r)
   (bw-last-pair (1- n) (bw-next-shift sh) (bh-quot q r sh d) (bh-reduce r sh d) d)))
(defun bw-answer (n sh q r d neg zero)
 (let ((pair (bw-last-pair n sh q r d)))
   (if (equal zero 1) 0 (bh-round (car pair) (cdr pair) d neg))))

(fgl::def-fgl-thm bw-register-step-widths
 :hyp (and (unsigned-byte-p 64 sh) (unsigned-byte-p 64 q) (unsigned-byte-p 65 r) (unsigned-byte-p 64 d))
 :concl (and (unsigned-byte-p 64 (bw-next-shift sh)) (unsigned-byte-p 64 (bh-quot q r sh d))
             (unsigned-byte-p 65 (bh-reduce r sh d)))
 :rule-classes nil)

(fgl::def-fgl-thm bw-original-word-digit-is-an-integer-digit
 :hyp (and (unsigned-byte-p 64 sh) (unsigned-byte-p 28 q) (unsigned-byte-p 28 r) (unsigned-byte-p 64 d))
 :concl (equal (cons (bh-quot q r sh d) (bh-reduce r sh d))
               (acl2::bd-digit (cons q r) (bw-bit sh) d))
 :rule-classes nil)
(fgl::def-fgl-thm bw-physical-shifter-supplies-next-prefix-bit
 :hyp (and (unsigned-byte-p 28 mag) (unsigned-byte-p 5 i) (< i 28))
 :concl (and (equal (bw-prefix (+ 1 i) mag)
                    (+ (* 2 (bw-prefix i mag)) (bw-bit (bw-shift-at i mag))))
             (equal (bw-next-shift (bw-shift-at i mag)) (bw-shift-at (+ 1 i) mag))
             (unsigned-byte-p 28 (bw-prefix i mag)) (unsigned-byte-p 64 (bw-shift-at i mag))
             (bitp (bw-bit (bw-shift-at i mag))))
 :rule-classes nil)
(fgl::def-fgl-thm bw-rms-shift-initialization-and-last-prefix
 :hyp (unsigned-byte-p 28 mag)
 :concl (and (equal (bw-prefix 0 mag) 0) (equal (bw-prefix 28 mag) mag)
             (equal (bw-shift-at 0 mag) (loghead 64 (ash mag 36))))
 :rule-classes nil)

(local (defthm bw-euclidean-prefix-limits-both-registers
 (implies (and (unsigned-byte-p 28 x) (posp d) (acl2::bd-good-pair x (cons q r) d))
          (and (unsigned-byte-p 28 q) (unsigned-byte-p 28 r)))
 :hints (("Goal" :in-theory (enable acl2::bd-good-pair unsigned-byte-p integer-range-p) :nonlinearp t))
 :rule-classes nil))
(local (defthm bw-index-is-small
 (implies (and (natp i) (< i 28)) (unsigned-byte-p 5 i))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm bw-physical-digit-preserves-numeric-prefix
 (implies (and (unsigned-byte-p 28 mag) (natp i) (< i 28) (unsigned-byte-p 64 d) (posp d)
               (equal sh (bw-shift-at i mag))
               (acl2::bd-good-pair (bw-prefix i mag) (cons q r) d))
          (and (equal (bw-next-shift sh) (bw-shift-at (+ 1 i) mag))
               (acl2::bd-good-pair (bw-prefix (+ 1 i) mag)
                   (cons (bh-quot q r sh d) (bh-reduce r sh d)) d)))
 :hints (("Goal" :use (bw-physical-shifter-supplies-next-prefix-bit
                  (:instance bw-euclidean-prefix-limits-both-registers (x (bw-prefix i mag)))
                  bw-original-word-digit-is-an-integer-digit
                  (:instance acl2::bd-digit-preserves-euclidean-representation
                    (acl2::n (bw-prefix i mag)) (acl2::pair (cons q r))
                    (acl2::d d) (acl2::bit (bw-bit sh))))
          :in-theory (e/d () (bw-shift-at bw-prefix bw-next-shift bw-bit bh-quot bh-reduce acl2::bd-good-pair acl2::bd-digit unsigned-byte-p))
          :do-not-induct t)) :rule-classes nil)

(defun bw-induct (n i sh q r d)
 (if (zp n) (list i sh q r)
   (bw-induct (1- n) (+ 1 i) (bw-next-shift sh) (bh-quot q r sh d) (bh-reduce r sh d) d)))

(defthm bw-complete-restoring-word-run-is-euclidean
 (implies (and (natp n) (natp i) (equal (+ n i) 28)
               (unsigned-byte-p 28 mag) (unsigned-byte-p 64 d) (posp d)
               (equal sh (bw-shift-at i mag))
               (acl2::bd-good-pair (bw-prefix i mag) (cons q r) d))
          (acl2::bd-good-pair mag (bw-last-pair n sh q r d) d))
 :hints (("Goal" :induct (bw-induct n i sh q r d)
          :in-theory (e/d (bw-last-pair) (bw-shift-at bw-prefix bw-next-shift bh-quot bh-reduce acl2::bd-good-pair unsigned-byte-p)))
         ("Subgoal *1/2" :use (bw-physical-digit-preserves-numeric-prefix)
          :do-not '(generalize eliminate-destructors) :do-not-induct t)
         ("Subgoal *1/1" :use (bw-rms-shift-initialization-and-last-prefix) :do-not-induct t))
 :rule-classes nil)

(defun bw-integer-rounded (q r d neg)
 (let* ((twice (* 2 r))
        (v (if (or (> twice d) (and (equal twice d) (logbitp 0 q))) (+ 1 q) q)))
   (if (equal neg 1) (- v) v)))
(local (defthm bw-integer-parity
 (implies (integerp q) (equal (oddp q) (logbitp 0 q)))
 :hints (("Goal" :in-theory (enable logbitp floor)))))
(local (defthm bw-logbit-rounding-is-mathematical-rounding
 (implies (integerp q)
   (equal (bw-integer-rounded q r d neg) (acl2::bd-rounded (cons q r) d (eql neg 1))))
 :hints (("Goal" :in-theory (e/d (bw-integer-rounded acl2::bd-rounded) (logbitp oddp))))))
(fgl::def-fgl-thm bw-rounding-bits
 :hyp (and (unsigned-byte-p 28 q) (unsigned-byte-p 28 r) (unsigned-byte-p 64 d) (unsigned-byte-p 1 neg))
 :concl (equal (bh-round q r d neg)
               (loghead 64 (bw-integer-rounded q r d neg)))
 :rule-classes nil)
(defthm bw-physical-signed-rounding-is-model-rounding
 (implies (and (unsigned-byte-p 28 q) (unsigned-byte-p 28 r) (unsigned-byte-p 64 d) (unsigned-byte-p 1 neg))
 (equal (bh-round q r d neg) (loghead 64 (acl2::bd-rounded (cons q r) d (eql neg 1)))))
 :hints (("Goal" :use (bw-rounding-bits) :in-theory (e/d () (bh-round acl2::bd-rounded bw-integer-rounded loghead)))) :rule-classes nil)
(fgl::def-fgl-thm bw-magnitude-of-an-rms-input
 :hyp (unsigned-byte-p 16 word)
 :concl (let ((n (ash (logext 16 word) 12)))
          (and (unsigned-byte-p 28 (abs n))
               (equal (bh-mag (loghead 64 n)) (abs n))
               (equal (logbitp 63 (loghead 64 n)) (< n 0))))
 :rule-classes nil)

(local (defthm bw-zero-pair (implies (posp d) (acl2::bd-good-pair 0 (cons 0 0) d))
 :hints (("Goal" :in-theory (enable acl2::bd-good-pair)))))
(local (defthm bw-join-round
 (implies (and (integerp x) (unsigned-byte-p 28 (abs x)) (unsigned-byte-p 64 d) (posp d)
               (consp pair) (acl2::bd-good-pair (abs x) pair d))
          (equal (bh-round (car pair) (cdr pair) d (if (< x 0) 1 0)) (loghead 64 (acl2::ssv-rne-div x d))))
 :hints (("Goal" :use ((:instance bw-euclidean-prefix-limits-both-registers (x (abs x)) (q (car pair)) (r (cdr pair)))
                       (:instance bw-physical-signed-rounding-is-model-rounding (q (car pair)) (r (cdr pair)) (neg (if (< x 0) 1 0)))
                       (:instance acl2::bd-exact-pair-rounds-as-the-approved-model (acl2::n x) (acl2::d d) (acl2::pair pair)))
          :in-theory (e/d () (bh-round acl2::bd-rounded acl2::ssv-rne-div acl2::bd-good-pair unsigned-byte-p abs loghead))
          :do-not-induct t))
 :rule-classes nil))
(local (defthm bw-last-pair-is-cons (consp (bw-last-pair n sh q r d))
 :hints (("Goal" :induct (bw-last-pair n sh q r d) :in-theory (disable bh-quot bh-reduce bw-next-shift)))))
(local (defthm bw-starting-zero-gives-good
 (implies (and (unsigned-byte-p 28 mag) (unsigned-byte-p 64 d) (posp d))
   (acl2::bd-good-pair mag (bw-last-pair 28 (loghead 64 (ash mag 36)) 0 0 d) d))
 :hints (("Goal" :use (bw-rms-shift-initialization-and-last-prefix
                     (:instance bw-complete-restoring-word-run-is-euclidean
                      (n 28) (i 0) (sh (loghead 64 (ash mag 36))) (q 0) (r 0)))
          :in-theory (disable bw-prefix bw-shift-at bw-last-pair acl2::bd-good-pair loghead ash) :do-not-induct t)) :rule-classes nil))

(defthm bw-28-word-iterations-round-to-the-model-on-every-lane
 (implies (and (unsigned-byte-p 16 word) (posp d) (unsigned-byte-p 64 d))
   (let* ((signed-n (ash (logext 16 word) 12)) (n (loghead 64 signed-n)))
      (equal (bw-answer 28 (loghead 64 (ash (bh-mag n) 36)) 0 0 d (if (logbitp 63 n) 1 0) 0)
             (loghead 64 (acl2::ssv-rne-div signed-n d)))))
 :hints (("Goal" :use (bw-magnitude-of-an-rms-input
                      (:instance bw-starting-zero-gives-good (mag (abs (ash (logext 16 word) 12))))
                      (:instance bw-join-round (x (ash (logext 16 word) 12))
                        (pair (bw-last-pair 28 (loghead 64 (ash (abs (ash (logext 16 word) 12)) 36)) 0 0 d))))
          :in-theory (e/d (bw-answer) (bh-round bh-mag bw-last-pair acl2::bd-good-pair
                      acl2::ssv-rne-div unsigned-byte-p loghead logext ash abs logbitp))
          :do-not-induct t)) :rule-classes nil)
