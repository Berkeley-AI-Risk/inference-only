(in-package "SV")
(include-book "source-sampler-cdf-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-draw-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-product-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-reference-result"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-local-sampling-entry-p (scores saved)
  (and (s03-local-mass-pass-ready-p scores saved) (equal (len scores) 512)
       (equal (nth 1 saved) 0) (equal (nth 7 saved) 0)
       (equal (logext 40 (nth 3 saved)) (acl2::ts-maximum (s03-signed-score-words scores)))
       (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))))

(defun-sk s03-bank-matches-the-reference-list-p (words row packed)
  (forall probe
    (implies (and (unsigned-byte-p 9 probe) (<= row probe) (< probe (+ row (len words))))
      (equal (s03-read-physical-sampler-row probe packed) (nth (- probe row) words))))
  :rewrite :direct)

(local (defthmd s03-a-matching-row-bank-still-matches-the-tail-at-the-next-address
  (implies (and (consp words) (natp row) (< row 512)
                (s03-bank-matches-the-reference-list-p words row packed))
    (and (equal (s03-read-physical-sampler-row row packed) (car words))
         (s03-bank-matches-the-reference-list-p (cdr words) (1+ row) packed)))
  :hints (("Goal"
           :use ((:instance s03-bank-matches-the-reference-list-p-necc (probe row))
                 (:instance s03-bank-matches-the-reference-list-p-necc
                            (probe (s03-bank-matches-the-reference-list-p-witness (cdr words) (1+ row) packed))))
           :expand ((s03-bank-matches-the-reference-list-p (cdr words) (1+ row) packed))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-bank-matches-the-reference-list-p s03-read-physical-sampler-row))))))

(local (defthmd s03-a-matching-reference-bank-is-ready-to-scan
  (implies (and (natp row) (<= (+ row (len words)) 512)
                (s03-bank-matches-the-reference-list-p words row packed))
    (s03-read-unprocessed-scores-p words row packed))
  :hints (("Goal" :induct (s03-read-unprocessed-scores-p words row packed)
           :in-theory (disable s03-bank-matches-the-reference-list-p s03-read-physical-sampler-row))
          ("Subgoal *1/2" :use s03-a-matching-row-bank-still-matches-the-tail-at-the-next-address))))

(defund s03-reference-sampling-masses (scores)
  (let ((signed (s03-signed-score-words scores)))
    (acl2::ts-masses signed (acl2::ts-maximum signed) acl2::*s03-source-sampling-image*)))

(local (defthmd s03-the-bank-agrees-if-it-has-the-right-row-at-its-witness
  (let ((probe (s03-bank-matches-the-reference-list-p-witness words row packed)))
    (implies (implies (and (unsigned-byte-p 9 probe) (<= row probe) (< probe (+ row (len words))))
               (equal (s03-read-physical-sampler-row probe packed) (nth (- probe row) words)))
      (s03-bank-matches-the-reference-list-p words row packed)))
  :hints (("Goal" :in-theory (union-theories '(s03-bank-matches-the-reference-list-p)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-the-written-mass-bank-matches-the-reference-list
  (implies (s03-local-sampling-entry-p scores saved)
    (let ((after (s03-run-local-mass-pass scores saved)))
      (s03-bank-matches-the-reference-list-p (s03-reference-sampling-masses scores) 0 (car (cddddr after)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-each-addressed-physical-mass-after-the-pass-is-the-reference-mass
                            (probe (s03-bank-matches-the-reference-list-p-witness
                                     (s03-reference-sampling-masses scores) 0
                                     (car (cddddr (s03-run-local-mass-pass scores saved))))))
                 (:instance s03-the-bank-agrees-if-it-has-the-right-row-at-its-witness
                            (words (s03-reference-sampling-masses scores)) (row 0)
                            (packed (car (cddddr (s03-run-local-mass-pass scores saved))))))
           :in-theory (e/d (s03-local-sampling-entry-p s03-reference-sampling-masses unsigned-byte-p integer-range-p)
                           (s03-local-mass-pass-ready-p s03-bank-matches-the-reference-list-p
                            s03-run-local-mass-pass s03-read-physical-sampler-row s03-signed-score-words
                            acl2::ts-masses acl2::ts-maximum))))))

(local (defthmd s03-four-live-mass-edges-produce-a-typed-sampler-state
  (s03-typed-sampler-registers-p (s03-live-sampler-four-mass-edges saved))
  :hints (("Goal"
           :use ((:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (saved (s03-live-sampler-edge (s03-live-sampler-edge (s03-live-sampler-edge saved))))
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-four-mass-edges s03-live-sampler-edge)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-mass-pass-preserves-the-register-widths
  (implies (s03-typed-sampler-registers-p saved)
    (s03-typed-sampler-registers-p (s03-run-local-mass-pass scores saved)))
  :hints (("Goal" :induct (s03-run-local-mass-pass scores saved)
           :in-theory (union-theories '(s03-run-local-mass-pass s03-four-live-mass-edges-produce-a-typed-sampler-state)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-positive-full-sampling-mass-contains-the-reference-target
  (let* ((masses (s03-reference-sampling-masses scores))
         (total (acl2::ts-total masses))
         (target (acl2::ts-target draw total)))
    (implies (and (equal (len scores) 512) (unsigned-byte-p 64 draw))
      (and (equal (len masses) 512) (acl2::ts-q30-masses-p masses)
           (unsigned-byte-p 40 total) (unsigned-byte-p 40 target) (< target total))))
  :hints (("Goal" :use ((:instance s03-source-masses-have-a-valid-selection-target (words scores)))
           :in-theory (enable s03-reference-sampling-masses)))))

(defund s03-local-sampling-after-masses (scores saved)
  (s03-run-local-mass-pass scores saved))

(defund s03-local-sampling-after-draw (scores saved)
  (s03-live-sampler-two-draw-edges (s03-local-sampling-after-masses scores saved)))

(defund s03-local-sampling-after-product (scores saved)
  (s03-run-local-product-clocks 64 (s03-local-sampling-after-draw scores saved)))

(defund s03-local-sampling-finish (scores saved)
  (s03-run-local-cdf-pass (s03-reference-sampling-masses scores)
    (s03-local-sampling-after-product scores saved)))

(local (defthmd s03-physical-local-mass-pass-produces-the-reached-draw-boundary
  (let ((next (s03-local-sampling-after-masses scores saved))
        (masses (s03-reference-sampling-masses scores)))
    (implies (s03-local-sampling-entry-p scores saved)
      (and (s03-typed-sampler-registers-p next) (equal (car next) 5)
           (equal (nth 1 next) 0) (equal (nth 7 next) (acl2::ts-total masses))
           (equal (nth 13 next) (nth 13 saved)) (equal (nth 14 next) (nth 14 saved))
           (s03-bank-matches-the-reference-list-p masses 0 (car (cddddr next))))))
  :hints (("Goal"
           :use (s03-the-written-mass-bank-matches-the-reference-list
                 s03-the-mass-pass-preserves-the-register-widths
                 stories260k-fit03-local-mass-pass-sums-the-reference-masses)
           :in-theory (e/d (s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                            s03-reference-sampling-masses s03-local-sampling-after-masses)
                           (s03-typed-sampler-registers-p s03-run-local-mass-pass
                            s03-bank-matches-the-reference-list-p s03-signed-score-words
                            acl2::ts-total acl2::ts-masses acl2::ts-maximum))))))

(local (defthmd s03-reference-draw-is-a-64-bit-word
  (unsigned-byte-p 64 (acl2::ts-draw words))
  :hints (("Goal" :in-theory (enable acl2::ts-draw acl2::ts-u64)))))

(local (defthmd s03-typed-phase-seven-product-inputs-meet-the-product-cut
  (implies (and (s03-typed-sampler-registers-p after) (equal (car after) 7)
                (equal (nth 1 after) 0) (unsigned-byte-p 40 (nth 7 after))
                (equal (nth 9 after) 0) (unsigned-byte-p 64 (nth 16 after)) (equal (nth 17 after) 0))
    (s03-saved-product-input-p after))
  :hints (("Goal" :in-theory (union-theories '(s03-typed-sampler-registers-p s03-saved-product-input-p
                                              (:e equal) (:e unsigned-byte-p))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-local-draw-boundary-sets-the-reference-word-and-supplies-the-product-cut
  (let* ((next (s03-local-sampling-after-draw scores saved))
         (masses (s03-reference-sampling-masses scores))
         (draw (acl2::ts-draw (list (nth 13 saved) (nth 14 saved)))))
    (implies (s03-local-sampling-entry-p scores saved)
      (and (s03-saved-product-input-p next) (equal (nth 17 next) 0) (equal (nth 9 next) 0)
           (equal (nth 7 next) (acl2::ts-total masses)) (equal (nth 16 next) draw)
           (s03-bank-matches-the-reference-list-p masses 0 (car (cddddr next))))))
  :hints (("Goal"
           :use (s03-physical-local-mass-pass-produces-the-reached-draw-boundary
                 (:instance s03-reference-draw-is-a-64-bit-word (words (list (nth 13 saved) (nth 14 saved))))
                 (:instance stories260k-fit03-two-local-draw-clocks-initialize-the-product-with-reference-randomness
                            (saved (s03-local-sampling-after-masses scores saved)))
                 (:instance s03-typed-phase-seven-product-inputs-meet-the-product-cut
                            (after (s03-local-sampling-after-draw scores saved)))
                 (:instance s03-positive-full-sampling-mass-contains-the-reference-target
                            (draw (acl2::ts-draw (list (nth 13 saved) (nth 14 saved))))))
           :in-theory (e/d (s03-local-sampling-entry-p s03-local-sampling-after-draw)
                           (s03-local-sampling-after-masses s03-live-sampler-two-draw-edges
                            s03-typed-sampler-registers-p s03-saved-product-input-p
                            s03-bank-matches-the-reference-list-p
                            acl2::ts-total acl2::ts-draw acl2::ts-target))))))

(local (defthmd s03-typed-product-termination-is-ready-for-the-ordered-cdf
  (let ((packed (car (cddddr after))))
    (implies (and (s03-typed-sampler-registers-p after)
                  (equal (car after) 8) (equal (nth 1 after) 0)
                  (equal (nth 2 after) 0) (equal (nth 8 after) 0)
                  (unsigned-byte-p 40 (nth 9 after))
                  (acl2::ts-q30-masses-p masses) (<= (len masses) 512)
                  (s03-bank-matches-the-reference-list-p masses 0 packed))
      (s03-local-cdf-pass-ready-p masses after)))
  :hints (("Goal"
           :use ((:instance s03-a-matching-reference-bank-is-ready-to-scan
                            (words masses) (row 0) (packed (car (cddddr after)))))
           :in-theory (e/d (s03-local-cdf-pass-ready-p s03-typed-sampler-registers-p
                            s03-four-state-words-fit-the-declared-widths-p s03-sampler-packed-rows-fit-p)
                           (s03-bank-matches-the-reference-list-p s03-read-unprocessed-scores-p
                            unsigned-byte-p integer-range-p 4vec-p 4vec->upper 4vec->lower))))))

(defthmd s03-local-product-boundary-is-initialized-for-the-reference-cdf-scan
  (let* ((next (s03-local-sampling-after-product scores saved))
         (masses (s03-reference-sampling-masses scores))
         (draw (acl2::ts-draw (list (nth 13 saved) (nth 14 saved))))
         (target (acl2::ts-target draw (acl2::ts-total masses))))
    (implies (s03-local-sampling-entry-p scores saved)
      (and (s03-local-cdf-pass-ready-p masses next) (equal (len masses) 512)
           (equal (nth 1 next) 0) (equal (nth 2 next) 0) (equal (nth 8 next) 0)
           (equal (nth 9 next) target) (< target (acl2::ts-total masses)))))
  :hints (("Goal"
           :use (s03-local-draw-boundary-sets-the-reference-word-and-supplies-the-product-cut
                 (:instance s03-reference-draw-is-a-64-bit-word (words (list (nth 13 saved) (nth 14 saved))))
                 (:instance s03-positive-full-sampling-mass-contains-the-reference-target
                            (draw (acl2::ts-draw (list (nth 13 saved) (nth 14 saved)))))
                 (:instance stories260k-fit03-local-product-clock-prefix-matches-the-compiled-arithmetic-run
                            (count 64) (saved (s03-local-sampling-after-draw scores saved)))
                 (:instance stories260k-fit03-sixty-four-local-product-clocks-produce-the-reference-target
                            (saved (s03-local-sampling-after-draw scores saved)))
                 (:instance stories260k-fit03-last-local-product-clock-initializes-the-cdf-registers
                            (count 64) (saved (s03-local-sampling-after-draw scores saved)))
                 (:instance s03-typed-product-termination-is-ready-for-the-ordered-cdf
                            (masses (s03-reference-sampling-masses scores))
                            (after (s03-local-sampling-after-product scores saved))))
           :in-theory (e/d (s03-local-sampling-entry-p s03-local-sampling-after-product
                            s03-product-run-reaches-the-last-bit-p s03-local-product-run-keeps-the-declared-widths)
                           (s03-local-cdf-pass-ready-p s03-local-mass-pass-ready-p s03-local-sampling-after-draw
                            s03-run-local-product-clocks s03-typed-sampler-registers-p s03-saved-product-input-p
                            s03-bank-matches-the-reference-list-p s03-reference-sampling-masses
                            s03-sampler-product-run s03-product-registers acl2::ts-total acl2::ts-draw acl2::ts-target)))))

(defthm stories260k-fit03-ordered-local-sampler-clocks-return-the-reference-sampled-token
  (implies (s03-local-sampling-entry-p scores saved)
    (equal (nth 2 (s03-local-sampling-finish scores saved))
           (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                 (list (nth 13 saved) (nth 14 saved))))))
  :hints (("Goal"
           :use (s03-local-product-boundary-is-initialized-for-the-reference-cdf-scan
                 (:instance stories260k-fit03-local-cdf-pass-selects-the-first-strict-interval-of-all-512-masses
                            (masses (s03-reference-sampling-masses scores))
                            (saved (s03-local-sampling-after-product scores saved))))
           :in-theory (e/d (s03-local-sampling-finish s03-reference-sampling-masses acl2::ts-sample)
                           (s03-run-local-cdf-pass s03-local-sampling-entry-p s03-local-sampling-after-product
                            s03-signed-score-words acl2::ts-maximum acl2::ts-masses acl2::ts-select
                            acl2::ts-total acl2::ts-draw acl2::ts-target acl2::ts-advance))))
  :rule-classes nil)
