(in-package "SV")

(include-book "projection-model-word-order" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-metadata-record (word slot)
  (loghead 32 (logtail (* 32 slot) word)))

(defund fq468-projection-metadata-emits-p (map k outs)
  (equal (fq468-frame-buffer-pin map 'metadata-take k outs) 1))

; A live metadata reader progresses from REQUEST (1) through WAIT (2) to
; EMIT (3). It scans every slot, forwarding real records and skipping zero
; padding. The final scan enters DONE (4) before it acknowledges that state.
(defund fq468-projection-metadata-reader-clock (group lanes map owner-map k outs)
  (let* ((phase (fq468-frame-buffer-pin map 'reader-state k outs))
         (word-index (fq468-frame-buffer-pin map 'metadata-word-index k outs))
         (slot (fq468-frame-buffer-pin map 'metadata-slot k outs))
         (lane (+ (* 8 word-index) slot))
         (held (fq468-frame-buffer-pin map 'metadata-saved-word k outs))
         (record (fq468-projection-metadata-record held slot))
         (load (fq468-projection-model-response-p owner-map k outs))
         (emit (fq468-projection-metadata-emits-p map k outs))
         (advance (and (equal phase 3) (if (< lane lanes) emit (equal record 0))))
         (last-slot (and advance (equal slot 7))))
    (and (member-equal phase '(1 2 3))
         (unsigned-byte-p 3 word-index) (unsigned-byte-p 3 slot)
         (implies load (equal phase 2))
         (equal (fq468-frame-buffer-pin map 'reader-state (+ 2 k) outs)
                (cond (load 3)
                      (last-slot (if (equal word-index 7) 4 1))
                      ((and (equal phase 1) (equal (fq468-frame-buffer-pin map 'metadata-request-take k outs) 1)) 2)
                      (t phase)))
         (equal (fq468-frame-buffer-pin map 'metadata-word-index (+ 2 k) outs)
                (if (and last-slot (< word-index 7)) (+ 1 word-index) word-index))
         (equal (fq468-frame-buffer-pin map 'metadata-slot (+ 2 k) outs)
                (cond ((or load last-slot) 0) (advance (+ 1 slot)) (t slot)))
         (equal (fq468-frame-buffer-pin map 'metadata-saved-word (+ 2 k) outs)
                (if load (fq468-frame-buffer-pin owner-map 'projection-response-word k outs) held))
         (implies emit
                  (and (equal phase 3) (< lane lanes)
                       (equal (fq468-frame-buffer-pin map 'metadata-row k outs) (+ (* 64 group) lane))
                       (equal (fq468-frame-buffer-pin map 'metadata-exponent k outs) (loghead 8 record))
                       (equal (fq468-frame-buffer-pin map 'metadata-multiplier k outs) (loghead 16 (logtail 8 record)))
                       (equal (fq468-frame-buffer-pin map 'metadata-last k outs)
                              (if (equal (+ 1 lane) lanes) 1 0)))))))

(defund fq468-projection-metadata-word-invariant (base returned map k outs image)
  (let ((phase (fq468-frame-buffer-pin map 'reader-state k outs))
        (word-index (fq468-frame-buffer-pin map 'metadata-word-index k outs)))
    (and (unsigned-byte-p 3 word-index)
         (case phase
           ((1 2) (equal returned word-index))
           (3 (and (equal returned (+ 1 word-index))
                   (equal (fq468-frame-buffer-pin map 'metadata-saved-word k outs)
                          (nth (+ base word-index) image))))
           (4 (equal returned 8))
           (otherwise nil)))))

(local (defthm fq468-projection-metadata-reader-retains-its-word-ordinal-on-a-clock
  (implies (and (fq468-projection-metadata-word-invariant base returned map k outs image)
                (fq468-projection-metadata-reader-clock group lanes map owner-map k outs)
                (equal (fq468-projection-model-response-p owner-map k outs)
                       (fq468-projection-ddr-retiring-p owner-map k outs))
                (implies (fq468-projection-model-response-p owner-map k outs)
                         (equal (fq468-frame-buffer-pin owner-map 'projection-response-word k outs)
                                (nth (+ base returned) image))))
           (fq468-projection-metadata-word-invariant base
             (fq468-projection-model-next-returned returned owner-map k outs) map (+ 2 k) outs image))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-metadata-word-invariant fq468-projection-metadata-reader-clock
                            fq468-projection-model-next-returned unsigned-byte-p integer-range-p)
                           (fq468-frame-buffer-pin fq468-projection-model-response-p fq468-projection-ddr-retiring-p
                            fq468-projection-metadata-emits-p fq468-projection-metadata-record nth loghead logtail))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-projection-metadata-window (n k base issued returned group lanes map owner-map outs image)
  (if (zp n) t
    (and (fq468-projection-metadata-reader-clock group lanes map owner-map k outs)
         (fq468-projection-model-region-clock base issued returned owner-map k outs image)
         (fq468-projection-metadata-window (1- n) (+ 2 k) base
           (fq468-projection-model-next-issued issued owner-map k outs)
           (fq468-projection-model-next-returned returned owner-map k outs) group lanes map owner-map outs image))))

(defun fq468-projection-metadata-returned-after (n k returned owner-map outs)
  (if (zp n) returned
    (fq468-projection-metadata-returned-after (1- n) (+ 2 k)
      (fq468-projection-model-next-returned returned owner-map k outs) owner-map outs)))

(defthm fq468-projection-metadata-history-binds-the-live-reader-word-to-the-image
  (implies (and (fq468-projection-model-region-invariant base issued returned owner-map k outs)
                (fq468-projection-metadata-word-invariant base returned map k outs image)
                (fq468-projection-metadata-window n k base issued returned group lanes map owner-map outs image))
           (fq468-projection-metadata-word-invariant base
            (fq468-projection-metadata-returned-after n k returned owner-map outs)
            map (fq468-after-clocks n k) outs image))
  :hints (("Goal"
           :induct (fq468-projection-metadata-window n k base issued returned group lanes map owner-map outs image)
           :in-theory (e/d (fq468-projection-metadata-window fq468-projection-metadata-returned-after fq468-after-clocks)
                           (fq468-frame-buffer-pin fq468-projection-metadata-reader-clock fq468-projection-model-region-clock
                            fq468-projection-model-region-invariant fq468-projection-metadata-word-invariant
                            fq468-projection-model-next-issued fq468-projection-model-next-returned))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-model-region-clock-preserves-its-cursors (map owner-map))
                 (:instance fq468-projection-model-region-response-has-the-next-image-word (map owner-map))
                 (:instance fq468-projection-model-region-retires-only-at-the-projection-port (map owner-map))
                 fq468-projection-metadata-reader-retains-its-word-ordinal-on-a-clock)
           :in-theory (e/d (fq468-projection-model-region-invariant)
                           (fq468-frame-buffer-pin fq468-projection-metadata-reader-clock fq468-projection-model-region-clock
                            fq468-projection-metadata-word-invariant fq468-projection-model-response-p
                            fq468-projection-ddr-consistent fq468-projection-model-pending-region
                            fq468-projection-ddr-retiring-p fq468-projection-model-next-issued fq468-projection-model-next-returned nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-metadata-emission-decodes-the-ordered-model-response
  (let* ((end (fq468-after-clocks n k))
         (word-index (fq468-frame-buffer-pin map 'metadata-word-index end outs))
         (slot (fq468-frame-buffer-pin map 'metadata-slot end outs))
         (lane (+ (* 8 word-index) slot))
         (record (fq468-projection-metadata-record (nth (+ base word-index) image) slot)))
    (implies (and (fq468-projection-model-region-invariant base issued returned owner-map k outs)
                  (fq468-projection-metadata-word-invariant base returned map k outs image)
                  (fq468-projection-metadata-window n k base issued returned group lanes map owner-map outs image)
                  (fq468-projection-metadata-reader-clock group lanes map owner-map end outs)
                  (fq468-projection-metadata-emits-p map end outs))
             (and (< lane lanes)
                  (equal (fq468-frame-buffer-pin map 'metadata-row end outs) (+ (* 64 group) lane))
                  (equal (fq468-frame-buffer-pin map 'metadata-exponent end outs) (loghead 8 record))
                  (equal (fq468-frame-buffer-pin map 'metadata-multiplier end outs) (loghead 16 (logtail 8 record)))
                  (equal (fq468-frame-buffer-pin map 'metadata-last end outs) (if (equal (+ 1 lane) lanes) 1 0)))))
  :hints (("Goal"
           :use fq468-projection-metadata-history-binds-the-live-reader-word-to-the-image
           :in-theory (e/d (fq468-projection-metadata-word-invariant fq468-projection-metadata-reader-clock)
                           (fq468-frame-buffer-pin fq468-after-clocks fq468-projection-metadata-record
                            fq468-projection-metadata-emits-p fq468-projection-model-region-invariant
                            fq468-projection-metadata-window fq468-projection-metadata-returned-after
                            fq468-projection-model-response-p nth loghead logtail))
           :do-not-induct t))
  :rule-classes nil)
