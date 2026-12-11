(in-package "SV")
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-gap-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-sum-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-physical-mass-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-typed-sampler-registers-p (saved)
  (and (true-listp saved) (equal (len saved) 18)
       (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)))

(defthm s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
  (and (s03-typed-sampler-registers-p (s03-service-sampler-state env))
       (s03-typed-sampler-registers-p (s03-sampler-local-clock saved inputs rom)))
  :hints (("Goal"
           :use (s03-saved-sampler-state-is-a-complete-register-list
                 s03-local-sampler-clock-returns-the-complete-register-list
                 (:instance stories260k-fit03-every-saved-sampler-word-fits-its-declared-width-in-four-state-logic
                            (prior env))
                 stories260k-fit03-the-local-source-sampler-clock-restores-all-declared-four-state-widths)
           :in-theory (union-theories '(s03-typed-sampler-registers-p) (theory 'minimal-theory)))))

(defund s03-live-sampler-edge (saved)
  (s03-sampler-local-clock saved '(1 0 0 0 0 0 0) acl2::*s03-packed-sampling-image*))

(local (defthmd s03-nth-sampler-row-data-is-the-sixth-register
  (equal (nth 5 saved) (cadr (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-nth-sampler-packed-data-is-the-fifth-register
  (equal (nth 4 saved) (car (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-mass-clock-aligns-register-projections
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 3 saved) (cadddr saved))
       (equal (nth 6 saved) (caddr (cddddr saved)))
       (equal (nth 7 saved) (cadddr (cddddr saved)))
       (equal (nth 10 saved) (caddr (cddddr (cddddr saved))))
       (equal (nth 13 saved) (cadr (cddddr (cddddr (cddddr saved)))))
       (equal (nth 14 saved) (caddr (cddddr (cddddr (cddddr saved))))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-mass-phase-read-projection
  (implies (and (equal (len saved) 18) (equal (car saved) 1)
                (unsigned-byte-p 9 (nth 1 saved)) (s03-sampler-packed-rows-fit-p (car (cddddr saved))))
    (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)))
      (equal (s03-select-sampler-field-expressions '("phase" "row_data") *s03-sampler-storage-names* next)
             (list 2 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved)))))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-reads-the-selected-physical-row)
           :in-theory (union-theories '(s03-select-sampler-field-expressions member-equal
                                       (:e equal) (:e not) s03-nth-sampler-row-data-is-the-sixth-register
                                       nth (:e zp) (:e binary-+) cdr-cons car-cons cons-equal)
                                      (theory 'minimal-theory))))))

(defthmd s03-live-sampler-read-score-edge
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 1)
                (unsigned-byte-p 9 (nth 1 saved)) (s03-sampler-packed-rows-fit-p (car (cddddr saved))))
    (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)
           (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data")
             (list 2 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved)))) saved)))
  :hints (("Goal"
           :use (s03-reconstruct-live-sampler-clock-from-its-written-fields s03-mass-phase-read-projection)
           :in-theory (union-theories '(s03-typed-sampler-registers-p (:e s03-live-sampler-written-fields)
                                       member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s03-live-sampler-gap-edge
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 2)
                (unsigned-byte-p 40 (nth 3 saved)) (unsigned-byte-p 40 (nth 5 saved)))
    (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)
           (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "difference")
             (list 3 (loghead 40 (- (logext 40 (nth 3 saved)) (logext 40 (nth 5 saved))))) saved)))
  :hints (("Goal"
           :use (s03-reconstruct-live-sampler-clock-from-its-written-fields
                 stories260k-fit03-local-sampler-clock-computes-the-signed-score-gap)
           :in-theory (union-theories '(s03-typed-sampler-registers-p (:e s03-live-sampler-written-fields)
                                       member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s03-live-sampler-lookup-edge
  (let ((address (ash (nth 6 saved) -8)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 3)
                  (unsigned-byte-p 40 (nth 6 saved)))
      (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) acl2::*s03-packed-sampling-image*)
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "mass")
               (list 4 (if (< address 4096) (nth address acl2::*s03-source-sampling-image*) 0)) saved))))
  :hints (("Goal"
           :use ((:instance s03-reconstruct-live-sampler-clock-from-its-written-fields
                            (rom acl2::*s03-packed-sampling-image*))
                 stories260k-fit03-local-sampler-clock-reads-the-reference-mass-table)
           :in-theory (union-theories '(s03-typed-sampler-registers-p (:e s03-live-sampler-written-fields)
                                       member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s03-live-sampler-sum-edge
  (let ((row (nth 1 saved)) (packed (nth 4 saved)) (total (nth 7 saved)) (mass (nth 10 saved)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 4)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
      (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row" "rows" "total")
               (list (if (equal row 511) 5 1) (loghead 9 (1+ row))
                     (s03-physical-mass-store row mass packed) (+ total mass)) saved))))
  :hints (("Goal"
           :use (s03-reconstruct-live-sampler-clock-from-its-written-fields
                 stories260k-fit03-local-sampler-clock-stores-the-mass-and-advances-the-total)
           :in-theory (union-theories '(s03-typed-sampler-registers-p (:e s03-live-sampler-written-fields)
                                       member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-lookup-in-range-returns-a-natural-table-entry
  (implies (unsigned-byte-p 12 address)
    (natp (nth address acl2::*s03-source-sampling-image*)))
  :hints (("Goal"
           :use (stories260k-fit03-source-packed-sampler-rom-has-the-authenticated-entry)
           :in-theory (e/d (s03-sampler-packed-mass) (nth loghead logtail))))))

(local (defthmd s03-known-score-gap-lookup-is-reference-mass
  (implies (and (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 word)
                (<= (logext 40 word) (logext 40 maximum)))
    (let ((address (ash (loghead 40 (- (logext 40 maximum) (logext 40 word))) -8)))
      (equal (if (< address 4096) (nth address acl2::*s03-source-sampling-image*) 0)
             (acl2::ts-mass (logext 40 maximum) (logext 40 word) acl2::*s03-source-sampling-image*))))
  :hints (("Goal"
           :use ((:instance s03-sampler-nonnegative-signed-difference-is-exact (score word))
                 (:instance s03-lookup-in-range-returns-a-natural-table-entry
                            (address (ash (- (logext 40 maximum) (logext 40 word)) -8)))
                 (:instance s03-lookup-index-fits-on-the-uncut-path
                            (difference (- (logext 40 maximum) (logext 40 word)))))
           :in-theory (e/d (acl2::ts-mass) (logext loghead ash nth))))))

(local (defthmd s03-physical-row-reference-mass-fits-31-bits
  (unsigned-byte-p 31 (acl2::ts-mass maximum score acl2::*s03-source-sampling-image*))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (list score)) (acl2::best maximum)
                            (acl2::table acl2::*s03-source-sampling-image*)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (acl2::ts-mass))))))

(defund s03-live-sampler-four-mass-edges (saved)
  (s03-live-sampler-edge (s03-live-sampler-edge
                         (s03-live-sampler-edge (s03-live-sampler-edge saved)))))

(local (defthm s03-two-sampler-steps-compose-at-a-read-register-state
  (let* ((word (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
         (gap (loghead 40 (- (logext 40 (nth 3 saved)) (logext 40 word)))))
    (implies (and
              (equal read-state (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                  '("phase" "row_data") (list 2 word) saved))
              (implies (and (equal (car read-state) 2)
                            (unsigned-byte-p 40 (nth 3 read-state)) (unsigned-byte-p 40 (nth 5 read-state)))
                (equal gap-state
                       (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "difference")
                         (list 3 (loghead 40 (- (logext 40 (nth 3 read-state)) (logext 40 (nth 5 read-state)))))
                         read-state)))
              (unsigned-byte-p 40 word) (unsigned-byte-p 40 (nth 3 saved)))
      (equal gap-state
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data" "difference")
               (list 3 word gap) saved))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-apply-field-updates (:e member-equal)
                                       s03-mass-clock-aligns-register-projections s03-nth-sampler-row-data-is-the-sixth-register
                                       car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-read-and-gap-have-the-reference-score-difference
  (let* ((word (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
         (after (s03-live-sampler-edge (s03-live-sampler-edge saved)))
         (gap (loghead 40 (- (logext 40 (nth 3 saved)) (logext 40 word)))))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 1)
                  (unsigned-byte-p 9 (nth 1 saved)) (s03-sampler-packed-rows-fit-p (car (cddddr saved)))
                  (unsigned-byte-p 40 word) (unsigned-byte-p 40 (nth 3 saved)))
      (equal after
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data" "difference")
               (list 3 word gap) saved))))
  :hints (("Goal"
           :use ((:instance s03-live-sampler-read-score-edge
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-live-sampler-gap-edge
                            (saved (s03-live-sampler-edge saved))
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-two-sampler-steps-compose-at-a-read-register-state
                            (read-state (s03-live-sampler-edge saved))
                            (gap-state (s03-live-sampler-edge (s03-live-sampler-edge saved)))))
           :in-theory (union-theories '(s03-live-sampler-edge) (theory 'minimal-theory))))))

(local (defthm s03-lookup-clock-composes-at-the-physical-gap-register
  (let* ((address (ash gap -8))
         (value (if (< address 4096) (nth address acl2::*s03-source-sampling-image*) 0))
         (read-address (ash (nth 6 gap-state) -8))
         (looked-up (if (< read-address 4096) (nth read-address acl2::*s03-source-sampling-image*) 0)))
    (implies (and (equal gap-state (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                    '("phase" "row_data" "difference") (list 3 word gap) saved))
                  (implies (and (equal (car gap-state) 3) (unsigned-byte-p 40 (nth 6 gap-state)))
                    (equal lookup-state (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                          '("phase" "mass") (list 4 looked-up) gap-state)))
                  (unsigned-byte-p 40 gap) (equal value mass))
      (equal lookup-state
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data" "difference" "mass")
               (list 4 word gap mass) saved))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-apply-field-updates (:e member-equal)
                                       s03-mass-clock-aligns-register-projections
                                       car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-gap-register-crop-is-a-forty-bit-word
  (unsigned-byte-p 40 (loghead 40 difference))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-loghead (bitops::size1 40) (bitops::size 40) (bitops::i difference)))
           :in-theory (e/d (nfix) (bitops::unsigned-byte-p-of-loghead loghead))))))

(local (defthmd s03-read-gap-and-lookup-have-the-reference-mass
  (let* ((maximum (nth 3 saved))
         (word (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
         (gap (loghead 40 (- (logext 40 maximum) (logext 40 word))))
         (mass (acl2::ts-mass (logext 40 maximum) (logext 40 word) acl2::*s03-source-sampling-image*))
         (after (s03-live-sampler-edge (s03-live-sampler-edge (s03-live-sampler-edge saved)))))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 1)
                  (unsigned-byte-p 9 (nth 1 saved)) (s03-sampler-packed-rows-fit-p (car (cddddr saved)))
                  (unsigned-byte-p 40 word) (unsigned-byte-p 40 maximum) (<= (logext 40 word) (logext 40 maximum)))
      (equal after
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data" "difference" "mass")
               (list 4 word gap mass) saved))))
  :hints (("Goal"
           :use (s03-read-and-gap-have-the-reference-score-difference
                 (:instance s03-live-sampler-lookup-edge
                            (saved (s03-live-sampler-edge (s03-live-sampler-edge saved)))
                            (seed 0) (index 0) (score 0))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (saved (s03-live-sampler-edge saved))
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-known-score-gap-lookup-is-reference-mass
                            (maximum (nth 3 saved))
                            (word (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved)))))
                 (:instance s03-lookup-clock-composes-at-the-physical-gap-register
                            (word (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
                            (gap (loghead 40 (- (logext 40 (nth 3 saved))
                                               (logext 40 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved)))))))
                            (mass (acl2::ts-mass (logext 40 (nth 3 saved))
                                                (logext 40 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
                                                acl2::*s03-source-sampling-image*))
                            (gap-state (s03-live-sampler-edge (s03-live-sampler-edge saved)))
                            (lookup-state (s03-live-sampler-edge (s03-live-sampler-edge (s03-live-sampler-edge saved))))))
           :in-theory (union-theories '(s03-live-sampler-edge s03-gap-register-crop-is-a-forty-bit-word)
                                      (theory 'minimal-theory))))))

(local (defthm s03-sum-clock-composes-at-the-physical-lookup-register
  (let ((row (nth 1 lookup-state)) (packed (nth 4 lookup-state))
        (total (nth 7 lookup-state)) (mass-at-clock (nth 10 lookup-state)))
    (implies (and (equal lookup-state (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                       '("phase" "row_data" "difference" "mass") (list 4 word gap mass) saved))
                  (implies (and (equal (car lookup-state) 4) (unsigned-byte-p 9 row)
                                (unsigned-byte-p 31 mass-at-clock) (unsigned-byte-p 39 total))
                    (equal next (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                  '("phase" "row" "rows" "total")
                                  (list (if (equal row 511) 5 1) (loghead 9 (1+ row))
                                        (s03-physical-mass-store row mass-at-clock packed) (+ total mass-at-clock))
                                  lookup-state)))
                  (unsigned-byte-p 9 (nth 1 saved)) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 (nth 7 saved)))
      (and (equal (car next) (if (equal (nth 1 saved) 511) 5 1))
           (equal (nth 1 next) (loghead 9 (1+ (nth 1 saved))))
           (equal (nth 3 next) (nth 3 saved))
           (equal (car (cddddr next)) (s03-physical-mass-store (nth 1 saved) mass (car (cddddr saved))))
           (equal (nth 7 next) (+ (nth 7 saved) mass))
           (equal (nth 10 next) mass)
           (equal (nth 13 next) (nth 13 saved))
           (equal (nth 14 next) (nth 14 saved)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-apply-field-updates (:e member-equal)
                                       s03-mass-clock-aligns-register-projections s03-nth-sampler-packed-data-is-the-fifth-register
                                       car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-four-local-source-clocks-store-one-reference-mass
  (let* ((row (nth 1 saved)) (maximum (nth 3 saved)) (packed (car (cddddr saved))) (total (nth 7 saved))
         (word (s03-read-physical-sampler-row row packed))
         (mass (acl2::ts-mass (logext 40 maximum) (logext 40 word) acl2::*s03-source-sampling-image*))
         (after (s03-live-sampler-four-mass-edges saved)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 1)
                  (unsigned-byte-p 9 row) (s03-sampler-packed-rows-fit-p packed)
                  (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 word)
                  (<= (logext 40 word) (logext 40 maximum)) (unsigned-byte-p 39 total))
      (and (equal (car after) (if (equal row 511) 5 1))
           (equal (nth 1 after) (loghead 9 (1+ row)))
           (equal (nth 3 after) maximum)
           (equal (car (cddddr after)) (s03-physical-mass-store row mass packed))
           (equal (nth 7 after) (+ total mass))
           (equal (nth 10 after) mass)
           (equal (nth 13 after) (nth 13 saved))
           (equal (nth 14 after) (nth 14 saved)))))
  :hints (("Goal"
           :use (s03-read-gap-and-lookup-have-the-reference-mass
                 (:instance s03-live-sampler-sum-edge
                            (saved (s03-live-sampler-edge (s03-live-sampler-edge (s03-live-sampler-edge saved))))
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (saved (s03-live-sampler-edge (s03-live-sampler-edge saved)))
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-physical-row-reference-mass-fits-31-bits
                            (maximum (logext 40 (nth 3 saved)))
                            (score (logext 40 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))))
                 (:instance s03-sum-clock-composes-at-the-physical-lookup-register
                            (word (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
                            (gap (loghead 40 (- (logext 40 (nth 3 saved))
                                               (logext 40 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved)))))))
                            (mass (acl2::ts-mass (logext 40 (nth 3 saved))
                                                (logext 40 (s03-read-physical-sampler-row (nth 1 saved) (car (cddddr saved))))
                                                acl2::*s03-source-sampling-image*))
                            (lookup-state (s03-live-sampler-edge (s03-live-sampler-edge (s03-live-sampler-edge saved))))
                            (next (s03-live-sampler-four-mass-edges saved))))
           :in-theory (union-theories '(s03-live-sampler-four-mass-edges s03-live-sampler-edge)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
