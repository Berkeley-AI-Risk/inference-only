(in-package "ACL2")
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthmd s03-the-consumed-draw-bit-is-zero-or-one
  (implies (natp bits)
    (or (equal (mod bits 2) 0) (equal (mod bits 2) 1)))
  :hints (("Goal"
           :use ((:instance mod-type (x bits) (y 2))
                 (:instance mod-bounded-by-modulus (x bits) (y 2)))
           :in-theory (e/d (mod) (floor mod-type mod-bounded-by-modulus))
           :do-not-induct t))))

(local (defthmd s03-averaging-two-natural-forty-bit-operands-preserves-the-accumulator-width
  (implies (and (unsigned-byte-p 40 target) (unsigned-byte-p 40 total) (natp bits))
    (unsigned-byte-p 40 (ts-product-step target total (mod bits 2))))
  :hints (("Goal"
           :use (s03-the-consumed-draw-bit-is-zero-or-one
                 (:instance floor-bounded-by-/ (x target) (y 2))
                 (:instance floor-bounded-by-/ (x (+ target total)) (y 2)))
           :in-theory (e/d (ts-product-step unsigned-byte-p integer-range-p nfix natp)
                           (floor mod floor-bounded-by-/))
           :do-not-induct t))))

(local (defthmd s03-shifting-the-draw-right-preserves-the-sixty-four-bit-width
  (implies (unsigned-byte-p 64 bits)
    (unsigned-byte-p 64 (ash bits -1)))
  :hints (("Goal"
           :use ((:instance floor-bounded-by-/ (x bits) (y 2)))
           :in-theory (e/d (ash unsigned-byte-p integer-range-p floor) (mod))
           :do-not-induct t))))

(local (defthmd s03-reference-product-width-field-projection
  (equal (tp-get field (tp-set key value sampled))
         (if (equal field key) value (tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-a-released-reference-multiply-pin-preserves-the-draw-and-target-widths
  (let* ((next (mv-nth 0 (ts-cycle pins edge rom sampled)))
         (bits (tp-get :draw-bits sampled))
         (total (tp-get :total sampled))
         (target (tp-get :target sampled)))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (not (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (equal (tp-get :phase sampled) :multiply)
                  (unsigned-byte-p 64 bits) (unsigned-byte-p 40 total) (unsigned-byte-p 40 target))
      (and (unsigned-byte-p 64 (tp-get :draw-bits next))
           (unsigned-byte-p 40 (tp-get :target next)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (s sampled) (field :draw-bits))
                 (:instance s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (s sampled) (field :target))
                 (:instance s03-averaging-two-natural-forty-bit-operands-preserves-the-accumulator-width
                            (target (tp-get :target sampled)) (total (tp-get :total sampled)) (bits (tp-get :draw-bits sampled)))
                 (:instance s03-shifting-the-draw-right-preserves-the-sixty-four-bit-width
                            (bits (tp-get :draw-bits sampled))))
           :in-theory (union-theories '(ts-sample-clock ts-update s03-reference-product-width-field-projection
                                        nfix natp unsigned-byte-p integer-range-p member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-released-nonterminal-reference-cdf-pin-keeps-the-selected-row-in-range
  (let ((next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (not (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (equal (tp-get :phase sampled) :cross)
                  (unsigned-byte-p 9 (tp-get :row sampled)) (not (equal (tp-get :row sampled) 511))
                  (unsigned-byte-p 9 (tp-get :selected sampled)))
      (unsigned-byte-p 9 (tp-get :selected next))))
  :hints (("Goal"
           :use ((:instance s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (s sampled) (field :selected)))
           :in-theory (union-theories '(ts-sample-clock ts-update s03-reference-product-width-field-projection
                                        nfix natp unsigned-byte-p integer-range-p member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
