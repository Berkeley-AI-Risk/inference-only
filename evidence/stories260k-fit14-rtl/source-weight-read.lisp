(in-package "SV")
(include-book "board-pins" :dir :fit14-source-front
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Specialize only clock phase and read-enable. The address, ROM image,
; and held output remain symbolic. The array is declared [0:260031], so
; word zero occupies the high end of the flattened SV vector.
(defun s260-weight-read-equation (en)
  (s14-node "weight_q" 10
    (acons "clk" 1
      (s14-delay (list (cons "clk" 0) (cons "weight_read" en)
                       (cons "weight_addr" "a") (cons "weight_rom" "m")
                       (cons "weight_q" "old"))))))

(defun s260-weight-sample (en addr packed old)
  (let ((env (list (cons "a" addr) (cons "m" packed) (cons "old" old))))
    (with-fast-alist env (svex-eval (s260-weight-read-equation en) env))))

(local
 (defthm s260-read-below-concat-width
   (implies (and (natp offset) (natp width) (natp total)
                 (<= (+ offset width) total) (integerp packed))
     (equal (4vec-part-select offset width (4vec-concat total packed high))
            (loghead width (logtail offset packed))))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec-part-select 4vec-zero-ext
                                      4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower
                                      2vec-p 2vec 2vec->val 4vec))
           (bitops::logbitp-reasoning))))

(local
 (defthm s260-concat-to-zero
   (implies (and (integerp x) (natp width))
            (equal (4vec-concat width x 0) (loghead width x)))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower
                                      2vec-p 2vec 2vec->val 4vec)))))

(defthm stories260k-rtl-synchronous-weight-port-selects-the-addressed-word
  (implies (and (bitp en) (natp addr) (<= addr 260031)
                (integerp packed) (integerp old))
    (equal (s260-weight-sample en addr packed old)
           (if (equal en 1) (loghead 10 (logtail (* 10 (- 260031 addr)) packed))
             (loghead 10 old))))
  :hints (("Goal" :cases ((equal en 1)) :nonlinearp t
           :use ((:instance s260-read-below-concat-width
                  (offset (* 10 (- 260031 addr))) (width 10) (total 2600320)
                  (high (4vec-x))))
           :in-theory (e/d (bitp s260-weight-sample svex-eval svexlist-eval svex-apply
                            natp svex-env-lookup 4vec-minus 4vec-times 2vec-p 2vec 2vec->val
                            4vec->upper 4vec->lower 4vec)
                           (s260-weight-read-equation 4vec-part-select))))
  :rule-classes nil)

; The least significant word in VL's packed image is the last element of
; the ascending source array. This induction is independent of the image.
(defun s260-pack-low-words (words)
  (if (atom words) 0
    (logapp 10 (car words) (s260-pack-low-words (cdr words)))))

(local
 (defthm s260-read-low-words
   (implies (and (natp i) (< i (len words)))
     (equal (loghead 10 (logtail (* 10 i) (s260-pack-low-words words)))
            (loghead 10 (nth i words))))
   :hints (("Goal" :induct (nth i words)
            :in-theory (enable s260-pack-low-words)))))

(defthm stories260k-rtl-enabled-weight-read-returns-the-initialized-array-entry
  (implies (and (true-listp words) (equal (len words) 260032)
                (natp addr) (<= addr 260031) (integerp old))
    (equal (s260-weight-sample 1 addr (s260-pack-low-words (reverse words)) old)
           (loghead 10 (nth addr words))))
  :hints (("Goal"
           :use ((:instance stories260k-rtl-synchronous-weight-port-selects-the-addressed-word
                  (packed (s260-pack-low-words (reverse words))) (en 1))
                 (:instance s260-read-low-words
                  (words (reverse words)) (i (- 260031 addr))))
           :do-not-induct t :in-theory (e/d (acl2::nth-of-rev acl2::nth-of-reverse)
                             (s260-weight-sample s260-pack-low-words s260-read-low-words revappend))))
  :rule-classes nil)
