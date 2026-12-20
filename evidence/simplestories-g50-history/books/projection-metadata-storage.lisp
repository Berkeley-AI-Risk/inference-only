(in-package "SV")

(include-book "projection-metadata-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/4vec" :dir :system)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; A stream bank has 64 rows, and each tile has 16. The two physical arrays
; use descending packed offsets. The output header has ascending lane offsets.
(defund fq468-projection-metadata-bank-row (rows lane map k outs)
  (let ((index (- (1- rows) lane)))
    (cons (4vec-part-select (* 8 index) 8 (fq468-frame-buffer-pin map 'exponent-bank k outs))
          (4vec-part-select (* 16 index) 16 (fq468-frame-buffer-pin map 'multiplier-bank k outs)))))

(defund fq468-projection-metadata-write-data (map k outs)
  (cons (fq468-frame-buffer-pin map 'write-exponent k outs)
        (fq468-frame-buffer-pin map 'write-multiplier k outs)))

(defund fq468-projection-metadata-bank-clock (rows lane map k outs)
  (equal (fq468-projection-metadata-bank-row rows lane map (+ 2 k) outs)
         (if (fq468-frame-buffer-transfers :write nil lane map k outs)
             (fq468-projection-metadata-write-data map k outs)
           (fq468-projection-metadata-bank-row rows lane map k outs))))

(defun fq468-projection-metadata-bank-window (n rows lane map k outs)
  (if (zp n) t
    (and (fq468-projection-metadata-bank-clock rows lane map k outs)
         (fq468-projection-metadata-bank-window (1- n) rows lane map (+ 2 k) outs))))

(defthm fq468-projection-metadata-row-keeps-its-last-physical-write
  (let ((write (fq468-frame-buffer-latest-clock :write nil lane n k map outs)))
    (implies (and (natp n) (natp k) (fq468-projection-metadata-bank-window n rows lane map k outs))
             (equal (fq468-projection-metadata-bank-row rows lane map (fq468-after-clocks n k) outs)
                    (if write (fq468-projection-metadata-write-data map write outs)
                      (fq468-projection-metadata-bank-row rows lane map k outs)))))
  :hints (("Goal"
           :induct (fq468-projection-metadata-bank-window n rows lane map k outs)
           :in-theory (e/d (fq468-projection-metadata-bank-window fq468-projection-metadata-bank-clock
                            fq468-frame-buffer-latest-clock fq468-after-clocks)
                           (fq468-frame-buffer-transfers fq468-projection-metadata-bank-row fq468-projection-metadata-write-data))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defund fq468-projection-header-row (lane map k outs)
  (cons (4vec-part-select (* 8 lane) 8 (fq468-frame-buffer-pin map 'header-exponents k outs))
        (4vec-part-select (* 16 lane) 16 (fq468-frame-buffer-pin map 'header-multipliers k outs))))

(defund fq468-projection-metadata-source-power (input-exp fields)
  (+ input-exp (logext 8 (car fields)) -15))

; A row's stream write must be the selected reader emission. The valid
; header lane is read from that memory. A later tile write stores the same
; multiplier and the checked exponent sum, and the row issue reads that tile.
(defthm fq468-projection-model-metadata-survives-the-header-and-tile-stores
  (let* ((header-clock (fq468-after-clocks header-ages header-k))
         (tile-clock (fq468-after-clocks tile-ages tile-k))
         (header (fq468-projection-header-row lane header-map header-clock outs))
         (fields (fq468-projection-metadata-write-data header-map reader-clock outs))
         (tile-row (fq468-projection-metadata-bank-row 16 tile-index tile-map tile-clock outs)))
    (implies
     (and (natp header-ages) (natp header-k) (natp tile-ages) (natp tile-k)
          (unsigned-byte-p 6 lane) (equal tile-index (loghead 4 lane)) (integerp input-exp)
          (equal (logext 8 (car fields)) (acl2::ssv-meta-exponent meta lane))
          (equal (cdr fields) (acl2::ssv-meta-multiplier meta lane))
          (fq468-projection-metadata-bank-window header-ages 64 lane header-map header-k outs)
          (equal (fq468-frame-buffer-latest-clock :write nil lane header-ages header-k header-map outs) reader-clock)
          reader-clock
          (equal header (fq468-projection-metadata-bank-row 64 lane header-map header-clock outs))
          (fq468-projection-metadata-bank-window tile-ages 16 tile-index tile-map tile-k outs)
          (equal (fq468-frame-buffer-latest-clock :write nil tile-index tile-ages tile-k tile-map outs) tile-write)
          tile-write
          (equal (fq468-projection-metadata-write-data tile-map tile-write outs)
                 (cons (loghead 8 (fq468-projection-metadata-source-power input-exp header)) (cdr header)))
          (signed-byte-p 8 (fq468-projection-metadata-source-power input-exp header)))
     (and (equal (car tile-row) (loghead 8 (+ input-exp (acl2::ssv-meta-exponent meta lane) -15)))
          (equal (cdr tile-row) (acl2::ssv-meta-multiplier meta lane))
          (equal (logext 8 (car tile-row)) (+ input-exp (acl2::ssv-meta-exponent meta lane) -15)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-metadata-row-keeps-its-last-physical-write
                   (n header-ages) (k header-k) (rows 64) (map header-map))
                 (:instance fq468-projection-metadata-row-keeps-its-last-physical-write
                   (n tile-ages) (k tile-k) (rows 16) (lane tile-index) (map tile-map)))
           :in-theory (e/d (fq468-projection-metadata-source-power acl2::logext-identity)
                            (fq468-projection-metadata-bank-window fq468-projection-metadata-write-data
                             fq468-projection-header-row fq468-projection-metadata-bank-row fq468-after-clocks
                             fq468-frame-buffer-latest-clock acl2::ssv-meta-exponent acl2::ssv-meta-multiplier
                             logext loghead signed-byte-p unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-ordered-metadata-response-supplies-the-retained-tile-row
  (let* ((emit (fq468-after-clocks n k))
         (lane (+ (* 8 (fq468-frame-buffer-pin reader-map 'metadata-word-index emit outs))
                  (fq468-frame-buffer-pin reader-map 'metadata-slot emit outs)))
         (tile-index (loghead 4 lane))
         (header-clock (fq468-after-clocks header-ages header-k))
         (header (fq468-projection-header-row lane header-map header-clock outs))
         (tile-clock (fq468-after-clocks tile-ages tile-k))
         (tile-row (fq468-projection-metadata-bank-row 16 tile-index tile-map tile-clock outs))
         (meta (acl2::ssv-region image base 8)))
    (implies
     (and (natp n) (natp k) (natp header-ages) (natp header-k) (natp tile-ages) (natp tile-k)
          (integerp input-exp) (unsigned-byte-p 6 lane)
          (fq468-projection-model-region-invariant base issued returned owner-map k outs)
          (fq468-projection-metadata-word-invariant base returned reader-map k outs image)
          (fq468-projection-metadata-window n k base issued returned group lanes reader-map owner-map outs image)
          (fq468-projection-metadata-reader-clock group lanes reader-map owner-map emit outs)
          (fq468-projection-metadata-emits-p reader-map emit outs)
          (qpw-wordsp image) (<= (+ base 8) (len image))
          (equal (fq468-projection-metadata-write-data header-map emit outs)
                 (cons (fq468-frame-buffer-pin reader-map 'metadata-exponent emit outs)
                       (fq468-frame-buffer-pin reader-map 'metadata-multiplier emit outs)))
          (fq468-projection-metadata-bank-window header-ages 64 lane header-map header-k outs)
          (equal (fq468-frame-buffer-latest-clock :write nil lane header-ages header-k header-map outs) emit)
          (equal header (fq468-projection-metadata-bank-row 64 lane header-map header-clock outs))
          (fq468-projection-metadata-bank-window tile-ages 16 tile-index tile-map tile-k outs)
          (equal (fq468-frame-buffer-latest-clock :write nil tile-index tile-ages tile-k tile-map outs) tile-write)
          tile-write
          (equal (fq468-projection-metadata-write-data tile-map tile-write outs)
                 (cons (loghead 8 (fq468-projection-metadata-source-power input-exp header)) (cdr header)))
          (signed-byte-p 8 (fq468-projection-metadata-source-power input-exp header)))
     (and (equal (car tile-row) (loghead 8 (+ input-exp (acl2::ssv-meta-exponent meta lane) -15)))
          (equal (cdr tile-row) (acl2::ssv-meta-multiplier meta lane))
          (equal (logext 8 (car tile-row)) (+ input-exp (acl2::ssv-meta-exponent meta lane) -15)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-accepted-metadata-is-the-fixed-row-multiplier-and-exponent (map reader-map))
                 (:instance fq468-projection-model-metadata-survives-the-header-and-tile-stores
                   (reader-clock (fq468-after-clocks n k)) (meta (acl2::ssv-region image base 8))
                   (lane (+ (* 8 (fq468-frame-buffer-pin reader-map 'metadata-word-index (fq468-after-clocks n k) outs))
                            (fq468-frame-buffer-pin reader-map 'metadata-slot (fq468-after-clocks n k) outs)))
                   (tile-index (loghead 4
                                 (+ (* 8 (fq468-frame-buffer-pin reader-map 'metadata-word-index (fq468-after-clocks n k) outs))
                                    (fq468-frame-buffer-pin reader-map 'metadata-slot (fq468-after-clocks n k) outs))))))
           :in-theory (e/d (fq468-projection-metadata-write-data)
                            (fq468-frame-buffer-pin fq468-after-clocks
                             fq468-projection-metadata-word-invariant fq468-projection-metadata-reader-clock
                             fq468-projection-model-region-invariant fq468-projection-metadata-window
                             fq468-projection-metadata-emits-p fq468-projection-metadata-bank-row
                             fq468-projection-metadata-bank-window fq468-projection-header-row
                             fq468-projection-metadata-source-power fq468-frame-buffer-latest-clock
                             acl2::ssv-region acl2::ssv-meta-exponent acl2::ssv-meta-multiplier acl2::ssv-bits
                             qpw-scalar-bits-are-loghead-logtail
                             qpw-wordsp logext loghead))
           :do-not-induct t))
  :rule-classes nil)
