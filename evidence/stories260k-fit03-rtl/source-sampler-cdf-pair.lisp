(in-package "SV")
(include-book "source-sampler-cdf-local-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-cdf-pair-register-positions
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 2 saved) (caddr saved))
       (equal (nth 4 saved) (car (cddddr saved)))
       (equal (nth 5 saved) (cadr (cddddr saved)))
       (equal (nth 8 saved) (car (cddddr (cddddr saved))))
       (equal (nth 9 saved) (cadr (cddddr (cddddr saved)))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-read-mass-phase-projection
  (let* ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
         (row (nth 1 saved)) (packed (car (cddddr saved))))
    (implies (and (equal (len saved) 18) (equal (car saved) 8)
                  (unsigned-byte-p 9 row) (s03-sampler-packed-rows-fit-p packed))
      (equal (s03-select-sampler-field-expressions '("phase" "row_data") *s03-sampler-storage-names* next)
             (list 9 (s03-read-physical-sampler-row row packed)))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-reads-the-selected-physical-row)
           :in-theory (union-theories '(s03-select-sampler-field-expressions s03-cdf-pair-register-positions
                                       member-equal (:e equal) (:e not) cdr-cons car-cons cons-equal)
                                      (theory 'minimal-theory))))))

(defthmd s03-read-mass-edge-replaces-only-phase-and-row-data
  (let ((row (nth 1 saved)) (packed (car (cddddr saved))))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 8)
                  (unsigned-byte-p 9 row) (s03-sampler-packed-rows-fit-p packed))
      (equal (s03-live-sampler-edge saved)
             (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data")
               (list 9 (s03-read-physical-sampler-row row packed)) saved))))
  :hints (("Goal"
           :use ((:instance s03-read-mass-phase-projection
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-reconstruct-live-sampler-clock-from-its-written-fields
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                       (:e s03-live-sampler-written-fields) member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-cross-clock-preserves-the-saved-masses-and-target
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 9))
    (let ((next (s03-live-sampler-edge saved)))
      (and (equal (car (cddddr next)) (car (cddddr saved)))
           (equal (nth 9 next) (nth 9 saved)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                       (:e s03-sampler-phase-retained-fields) s03-select-sampler-field-expressions
                                       s03-cdf-pair-register-positions member-equal car-cons cdr-cons cons-equal
                                       (:e not) (:e equal) (:e consp))
                                      (theory 'minimal-theory))))))

(defund s03-live-sampler-two-cdf-edges (saved)
  (s03-live-sampler-edge (s03-live-sampler-edge saved)))

(local (defthm s03-read-then-cross-compose-at-the-loaded-mass-register
  (let* ((row (nth 1 saved)) (packed (car (cddddr saved)))
         (prefix (nth 8 saved)) (target (nth 9 saved)) (selected (nth 2 saved))
         (mass (s03-read-physical-sampler-row row packed))
         (cross-row (nth 1 loaded)) (cross-prefix (nth 8 loaded)) (cross-target (nth 9 loaded))
         (cross-selected (nth 2 loaded)) (cross-mass (nth 5 loaded)))
    (implies (and (equal loaded (s03-sampler-apply-field-updates *s03-sampler-storage-names*
                                  '("phase" "row_data") (list 9 mass) saved))
                  (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected)
                  (implies (and (equal (car loaded) 9) (unsigned-byte-p 39 cross-prefix)
                                (unsigned-byte-p 31 cross-mass) (unsigned-byte-p 40 cross-target)
                                (unsigned-byte-p 9 cross-row) (unsigned-byte-p 9 cross-selected))
                    (equal (list (car next) (nth 1 next) (nth 2 next) (nth 8 next))
                           (list (if (equal cross-row 511) 0 8) (loghead 9 (1+ cross-row))
                                 (if (acl2::ts-cdf-cross-p cross-prefix cross-mass cross-target) cross-row cross-selected)
                                 (+ cross-prefix cross-mass))))
                  (implies (equal (car loaded) 9)
                    (and (equal (car (cddddr next)) (car (cddddr loaded)))
                         (equal (nth 9 next) (nth 9 loaded)))))
      (and (equal (car next) (if (equal row 511) 0 8))
           (equal (nth 1 next) (loghead 9 (1+ row)))
           (equal (nth 2 next) (if (acl2::ts-cdf-cross-p prefix mass target) row selected))
           (equal (car (cddddr next)) packed)
           (equal (nth 8 next) (+ prefix mass))
           (equal (nth 9 next) target))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-cdf-pair-register-positions s03-sampler-apply-field-updates
                                       (:e member-equal) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-two-local-cdf-clocks-read-and-cross-the-physical-mass-row
  (let* ((row (nth 1 saved)) (packed (car (cddddr saved)))
         (prefix (nth 8 saved)) (target (nth 9 saved)) (selected (nth 2 saved))
         (mass (s03-read-physical-sampler-row row packed))
         (next (s03-live-sampler-two-cdf-edges saved)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 8)
                  (s03-sampler-packed-rows-fit-p packed)
                  (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
      (and (equal (car next) (if (equal row 511) 0 8))
           (equal (nth 1 next) (loghead 9 (1+ row)))
           (equal (nth 2 next) (if (acl2::ts-cdf-cross-p prefix mass target) row selected))
           (equal (car (cddddr next)) packed)
           (equal (nth 8 next) (+ prefix mass))
           (equal (nth 9 next) target))))
  :hints (("Goal"
           :use (s03-read-mass-edge-replaces-only-phase-and-row-data
                 (:instance s03-read-then-cross-compose-at-the-loaded-mass-register
                            (loaded (s03-live-sampler-edge saved)) (next (s03-live-sampler-two-cdf-edges saved)))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-cross-clock-preserves-the-saved-masses-and-target (saved (s03-live-sampler-edge saved)))
                 (:instance stories260k-fit03-local-cdf-clock-updates-the-saved-prefix-interval-and-selection
                            (saved (s03-live-sampler-edge saved))
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-live-sampler-two-cdf-edges
                                       s03-typed-sampler-registers-p cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
