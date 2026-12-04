(in-package "ACL2")
(include-book "attention-initial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-read-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom))))
(defthm s14-actual-score-chooses-positive-m2-probability
 (s14-probability-p (s14-exp-selected-by-score h j ram (stories260k-fixed-rom) tape))
 :hints (("Goal" :use ((:instance s14-m1-fixed-exp-read-is-positive-at-every-legal-index
     (i (max 0 (min 4096 (s14-score-difference h j ram (stories260k-fixed-rom) tape))))))
           :in-theory (e/d (s14-probability-p s14-integer-between s14-score-difference s14-exp-selected-by-score
                             s14-m1-op tp-value posp)
                         (stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read))
           :do-not-induct t)))
(defun s14-cached-values-are-a16 (n j h k ell ram rom tape)
 (if (zp n) t
  (and (signed-byte-p 16 (tp-read (list :vc ell j (+ (* 8 (floor h 2)) k)) ram rom tape))
       (s14-cached-values-are-a16 (1- n) (1+ j) h k ell ram rom tape))))
(defthmd s14-m2-attention-pairs-admissible-from-cached-value-widths
 (implies (s14-cached-values-are-a16 n j h k ell ram (stories260k-fixed-rom) tape)
          (s14-attention-inputsp (s14-attention-model-pairs n j h k ell ram (stories260k-fixed-rom) tape)))
 :hints (("Goal" :induct (s14-attention-model-pairs n j h k ell ram (stories260k-fixed-rom) tape)
   :in-theory (e/d (s14-cached-values-are-a16 s14-attention-inputsp s14-attention-model-pairs)
            (stories260k-fixed-rom (:e stories260k-fixed-rom) s14-exp-selected-by-score s14-probability-p
             tp-read signed-byte-p floor)))))
(local (defthmd s14-attention-take-five-then-last-four
 (equal (tp-run-plan (tp-attend ell pos) ram rom tape)
        (tp-run-plan (nthcdr 5 (tp-attend ell pos)) (s14-attention-before-prob ell pos ram rom tape) rom tape))
 :hints (("Goal" :in-theory (e/d (tp-attend tp-run-plan s14-attention-before-prob tp-block)
                                 (tp-run-block tp-count s14-reference-span-is-the-m1-block-suffix))
          :do-not-induct t))))
(defthm s14-trained-full-attention-has-a-positive-denominator-and-a16-output
 (let* ((rom (stories260k-fixed-rom)) (initial (s14-attention-before-prob ell pos ram rom tape))
        (q (+ (* 8 h) k))
        (pre-div (s14-attention-score-suffix-state 3 ell pos initial rom tape))
        (out (tp-run-plan (tp-attend ell pos) ram rom tape)))
  (implies (and (natp ell) (natp pos) (< pos 128) (natp h) (< h 8) (natp k) (< k 8)
                (s14-cached-values-are-a16 (1+ pos) 0 h k ell initial rom tape))
    (let ((den (tp-read (list :sum h) pre-div rom tape)) (dot (tp-read (list :att q) pre-div rom tape))
          (value (tp-read (list :att q) out rom tape)))
      (and (posp den) (signed-byte-p 40 den) (signed-byte-p 56 dot)
           (equal value (s14-m1-op :div dot den 0)) (signed-byte-p 16 value)))))
 :hints (("Goal" :use ((:instance s14-attention-take-five-then-last-four (rom (stories260k-fixed-rom)))
                 (:instance s14-attention-initial-state-has-zero-sums-at-the-lut-block (rom (stories260k-fixed-rom)))
                 (:instance s14-m2-attention-pairs-admissible-from-cached-value-widths
                    (n (1+ pos)) (j 0) (ram (s14-attention-before-prob ell pos ram (stories260k-fixed-rom) tape)))
                 (:instance s14-four-real-attention-blocks-produce-positive-sum-and-a16-coordinate
                    (rom (stories260k-fixed-rom))
                    (ram (s14-attention-before-prob ell pos ram (stories260k-fixed-rom) tape))))
           :in-theory (theory 'minimal-theory) :do-not-induct t))
 :rule-classes nil)
