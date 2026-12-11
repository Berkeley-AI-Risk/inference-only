(in-package "SV")
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-product-registers (saved)
  (list (nth 9 saved) (nth 16 saved) (nth 17 saved) (car saved)))

(defund s03-configured-local-product-clock (saved)
  (s03-sampler-local-clock saved '(1 0 0 0 0 0 0) acl2::*s03-packed-sampling-image*))

(defund s03-saved-product-input-p (saved)
  (and (true-listp saved) (equal (len saved) 18) (equal (car saved) 7)
       (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
       (unsigned-byte-p 9 (nth 1 saved)) (unsigned-byte-p 40 (nth 7 saved))
       (unsigned-byte-p 40 (nth 9 saved)) (unsigned-byte-p 64 (nth 16 saved))
       (unsigned-byte-p 6 (nth 17 saved))))

(local (defthmd s03-product-setup-register-positions
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 2 saved) (caddr saved))
       (equal (nth 7 saved) (cadddr (cddddr saved)))
       (equal (nth 8 saved) (car (cddddr (cddddr saved))))
       (equal (nth 9 saved) (cadr (cddddr (cddddr saved))))
       (equal (nth 16 saved) (car (cddddr (cddddr (cddddr (cddddr saved))))))
       (equal (nth 17 saved) (cadr (cddddr (cddddr (cddddr (cddddr saved)))))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-width-correct-product-state-is-sufficient-for-the-source-check
  (implies (s03-saved-product-input-p saved)
    (and (4vec-p (nth 2 saved)) (4vec-p (nth 8 saved))
         (unsigned-byte-p 9 (4vec->upper (nth 2 saved))) (unsigned-byte-p 9 (4vec->lower (nth 2 saved)))
         (unsigned-byte-p 40 (4vec->upper (nth 8 saved))) (unsigned-byte-p 40 (4vec->lower (nth 8 saved)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-saved-product-input-p s03-four-state-words-fit-the-declared-widths-p
                                       s03-product-setup-register-positions car-cons cdr-cons (:e car) (:e cdr)
                                       (:e endp) (:e equal) (:e consp))
                                      (theory 'minimal-theory))))))

(defthmd s03-product-physical-update-reads-the-selected-next-words
  (implies (s03-saved-product-input-p saved)
    (let* ((next (s03-configured-local-product-clock saved))
           (index (nth 17 saved)) (draw (nth 16 saved)) (work (nth 9 saved)) (total (nth 7 saved))
           (last (equal index 63)))
      (and (equal (s03-product-registers next)
                  (list (ash (+ work (if (logbitp 0 draw) total 0)) -1) (ash draw -1)
                        (loghead 6 (1+ index)) (if last 8 7)))
           (equal (nth 1 next) (if last 0 (nth 1 saved)))
           (equal (nth 2 next) (if last 0 (nth 2 saved)))
           (equal (nth 8 next) (if last 0 (nth 8 saved))))))
  :hints (("Goal"
           :use (s03-width-correct-product-state-is-sufficient-for-the-source-check
                 (:instance stories260k-fit03-local-sampler-product-clock-computes-the-target-and-starts-cdf
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-configured-local-product-clock s03-product-registers s03-saved-product-input-p
                                       s03-select-sampler-field-expressions s03-product-setup-register-positions
                                       (:e s03-live-sampler-written-fields) (:e member-equal) car-cons cdr-cons
                                       (:e equal) (:e not) cons-equal)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-product-physical-update-preserves-the-running-total
  (implies (s03-saved-product-input-p saved)
    (equal (nth 7 (s03-configured-local-product-clock saved)) (nth 7 saved)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-configured-local-product-clock s03-saved-product-input-p
                                       s03-select-sampler-field-expressions s03-product-setup-register-positions
                                       (:e s03-sampler-phase-retained-fields) (:e member-equal) member-equal car-cons cdr-cons
                                       (:e equal) (:e not) cons-equal)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-product-steps-simulate-the-numerical-accumulator
  (implies (s03-saved-product-input-p saved)
    (let ((next (s03-configured-local-product-clock saved))
          (index (nth 17 saved)) (work (nth 9 saved)) (draw (nth 16 saved)) (total (nth 7 saved)))
      (and (equal (s03-product-registers next) (s03-sampler-product-next work draw total index))
           (equal (nth 7 next) total)
           (implies (equal index 63) (equal (list (nth 1 next) (nth 2 next) (nth 8 next)) '(0 0 0))))))
  :hints (("Goal"
           :use (s03-product-physical-update-reads-the-selected-next-words
                 s03-product-physical-update-preserves-the-running-total
                 (:instance stories260k-fit03-sampler-product-clock
                            (work (nth 9 saved)) (draw (nth 16 saved)) (total (nth 7 saved)) (index (nth 17 saved))))
           :in-theory (union-theories '(s03-saved-product-input-p s03-sampler-product-next)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
