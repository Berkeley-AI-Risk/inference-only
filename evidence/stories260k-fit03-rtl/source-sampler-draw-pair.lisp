(in-package "SV")
(include-book "source-sampler-draw-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-live-draw-sum-edge-updates-the-sum-register
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 5)
                (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved)))
    (equal (s03-live-sampler-edge saved)
           (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "sum_words")
             (list 6 (acl2::ts-u64 (+ (nth 13 saved) (nth 14 saved)))) saved)))
  :hints (("Goal"
           :use ((:instance s03-reconstruct-live-sampler-clock-from-its-written-fields
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance stories260k-fit03-local-sampler-clock-computes-the-sum-of-the-saved-rng-words
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                       (:e s03-live-sampler-written-fields) member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-live-draw-rotate-edge-initializes-the-product-registers
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 6)
                (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 15 saved)))
    (equal (s03-live-sampler-edge saved)
           (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "draw_bits" "bit_index" "target_work")
             (list 7 0 (acl2::ts-u64 (+ (acl2::ts-rotl (nth 15 saved) 17) (nth 13 saved))) 0) saved)))
  :hints (("Goal"
           :use ((:instance s03-reconstruct-live-sampler-clock-from-its-written-fields
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance stories260k-fit03-local-sampler-clock-completes-the-draw-and-initializes-multiplication
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                       (:e s03-live-sampler-written-fields) member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-draw-clock-field-indices
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 7 saved) (cadddr (cddddr saved)))
       (equal (nth 9 saved) (cadr (cddddr (cddddr saved))))
       (equal (nth 13 saved) (cadr (cddddr (cddddr (cddddr saved)))))
       (equal (nth 14 saved) (caddr (cddddr (cddddr (cddddr saved)))))
       (equal (nth 15 saved) (cadddr (cddddr (cddddr (cddddr saved)))))
       (equal (nth 16 saved) (car (cddddr (cddddr (cddddr (cddddr saved))))))
       (equal (nth 17 saved) (cadr (cddddr (cddddr (cddddr (cddddr saved)))))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-reference-draw-crops-only-once
  (equal (acl2::ts-rotl (acl2::ts-u64 x) n) (acl2::ts-rotl x n))
  :hints (("Goal" :in-theory (enable acl2::ts-rotl acl2::ts-u64)))))

(local (defthmd s03-reference-sampler-sum-is-a-defined-u64-word
  (and (unsigned-byte-p 64 (acl2::ts-u64 sum))
       (implies (unsigned-byte-p 64 sum) (equal (acl2::ts-u64 sum) sum)))
  :hints (("Goal" :in-theory (e/d (acl2::ts-u64) (loghead))))))

(local (defthm s03-draw-rotate-uses-the-preceding-sum-register-update
  (let* ((lo (nth 13 saved)) (hi (nth 14 saved)) (sum (acl2::ts-u64 (+ lo hi))))
    (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal after-sum (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "sum_words")
                                    (list 6 sum) saved))
                  (implies (and (equal (car after-sum) 6)
                                (unsigned-byte-p 64 (nth 13 after-sum)) (unsigned-byte-p 64 (nth 15 after-sum)))
                    (equal after-draw
                           (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                             '("phase" "draw_bits" "bit_index" "target_work")
                             (list 7 0 (acl2::ts-u64 (+ (acl2::ts-rotl (nth 15 after-sum) 17) (nth 13 after-sum))) 0)
                             after-sum))))
      (and (equal (car after-draw) 7)
           (equal (nth 1 after-draw) (nth 1 saved))
           (equal (car (cddddr after-draw)) (car (cddddr saved)))
           (equal (nth 7 after-draw) (nth 7 saved))
           (equal (nth 9 after-draw) 0)
           (equal (nth 13 after-draw) lo)
           (equal (nth 14 after-draw) hi)
           (equal (nth 16 after-draw) (acl2::ts-draw (list lo hi)))
           (equal (nth 17 after-draw) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-draw-clock-field-indices s03-reference-sampler-sum-is-a-defined-u64-word
                                       s03-reference-draw-crops-only-once
                                       s03-sampler-apply-field-updates acl2::ts-draw car-cons cdr-cons
                                       (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defund s03-live-sampler-two-draw-edges (saved)
  (s03-live-sampler-edge (s03-live-sampler-edge saved)))

(defthm stories260k-fit03-two-local-draw-clocks-initialize-the-product-with-reference-randomness
  (let ((next (s03-live-sampler-two-draw-edges saved)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 5)
                  (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved)))
      (and (s03-typed-sampler-registers-p next)
           (equal (car next) 7)
           (equal (nth 1 next) (nth 1 saved))
           (equal (car (cddddr next)) (car (cddddr saved)))
           (equal (nth 7 next) (nth 7 saved))
           (equal (nth 9 next) 0)
           (equal (nth 13 next) (nth 13 saved))
           (equal (nth 14 next) (nth 14 saved))
           (unsigned-byte-p 64 (nth 16 next))
           (equal (nth 16 next) (acl2::ts-draw (list (nth 13 saved) (nth 14 saved))))
           (equal (nth 17 next) 0))))
  :hints (("Goal"
           :use (s03-live-draw-sum-edge-updates-the-sum-register
                 (:instance s03-live-draw-rotate-edge-initializes-the-product-registers
                            (saved (s03-live-sampler-edge saved)))
                 (:instance s03-draw-rotate-uses-the-preceding-sum-register-update
                            (after-sum (s03-live-sampler-edge saved))
                            (after-draw (s03-live-sampler-two-draw-edges saved)))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (saved (s03-live-sampler-edge saved))
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-live-sampler-two-draw-edges
                                       s03-reference-sampler-sum-is-a-defined-u64-word acl2::ts-draw car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
