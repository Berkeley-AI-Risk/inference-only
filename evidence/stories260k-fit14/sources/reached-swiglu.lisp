(in-package "ACL2")
(include-book "trained-swiglu" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "ff-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(defthm s14-trained-layer-swiglu-numerator-divisor-and-output-fit-without-data-premises
 (implies (and (natp i) (< i 172) (natp ell))
  (let* ((rom (stories260k-fixed-rom)) (row (s14-reached-swiglu-row i ell pos ram rom tape))
         (bl (s14-swiglu-block ell pos)) (before (s14-reference-span 7 (* 9 i) bl row rom tape))
         (out (s14-reference-span 9 (* 9 i) bl row rom tape))
         (num (tp-read '(:b) before rom tape)) (den (tp-read '(:a) before rom tape)))
   (and (signed-byte-p 62 num) (signed-byte-p 64 num) (posp den) (signed-byte-p 41 den)
        (equal (tp-read (list :gate i) out rom tape) (s14-m1-op :sat (s14-m1-op :div num den 0) 0 0))
        (signed-byte-p 16 (tp-read (list :gate i) out rom tape)))))
 :hints (("Goal" :use ((:instance s14-swiglu-reads-a16-for-every-row-and-leaves-w2-only-a16-inputs
                                   (rom (stories260k-fixed-rom)))
                      (:instance s14-real-trained-swiglu-gate-and-up-are-safe-through-div-and-sat
                                 (ram (s14-reached-swiglu-row i ell pos ram (stories260k-fixed-rom) tape))))
         :in-theory (theory 'minimal-theory) :do-not-induct t)) :rule-classes nil)
