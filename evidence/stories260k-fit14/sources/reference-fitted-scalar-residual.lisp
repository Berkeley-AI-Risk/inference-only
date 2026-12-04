; Original residual ADD/SAT pairs at PCs 57–58 and 88–89.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-residual-run
  s14-reset-layer-entry s14-m1-layer-state m5d-computational-prefix-at-site m5d-live-coordinate-p
  m5d-hardware-coordinate-p m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))

(local
 (defund m5d-residual-weight-bank (pc)
   (if (< pc 88) :wo :w2)))

(local
 (defthm m5d-scalar-residual-site-coordinates
  (implies (and (member-equal pc '(57 58 88 89))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (let* ((w (m5d-residual-weight-bank pc))
           (cut (+ 3 (car (s14-stage-projection w))))
           (off (m5d-within-block pc)))
      (and (equal j 0) (equal k 0) (natp i) (< i 64) (natp off) (< off 2)
           (natp pc) (< pc 90) (natp ell) (< ell 5) (natp pos) (< pos 128)
           (equal (m5d-source-block pc ell pos) (s14-residual-block ell pos))
           (equal (m5d-pc-index pc ell pos i j k) (+ (* 2 i) off))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (take cut (tp-layer ell pos))))))
  :rule-classes nil
  :hints (("Goal" :cases ((equal pc 57) (equal pc 58) (equal pc 88) (equal pc 89))
    :in-theory (e/d (m5d-residual-weight-bank s14-stage-projection m5d-live-coordinate-p
                     m5d-hardware-coordinate-p m5d-source-block m5d-pc-index m5d-flat-index
                     m5d-pc-dim m5d-body-width m5d-within-block m5d-layout m5d-local-blocks
                     m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend
                     tp-block s14-residual-block nth nthcdr take)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-residual-entry-x-and-out-have-the-trained-a16-width
  (let* ((rom (stories260k-fixed-rom))
         (w (m5d-residual-weight-bank pc))
         (cut (+ 3 (car (s14-stage-projection w))))
         (start (s14-reset-layer-entry pos ell rom tape))
         (entry (s14-m1-layer-state cut ell pos start rom tape)))
    (implies (and (member-equal pc '(57 58 88 89))
                  (natp i) (< i 64) (natp ell) (< ell 5) (natp pos) (< pos 128))
      (and (signed-byte-p 16 (tp-read (list :x i) entry rom tape))
           (signed-byte-p 16 (tp-read (list :out i) entry rom tape)))))
  :hints (("Goal"
    :cases ((< pc 88))
    :use ((:instance s14-trained-x-is-a16-at-every-ar-fn-or-final-rms-entry (gain :an) (q i))
          (:instance s14-trained-x-is-a16-at-every-ar-fn-or-final-rms-entry (gain :fn) (q i))
          (:instance s14-every-trained-projection-from-reset-has-a-signed33-dot-and-a16-write
            (w (m5d-residual-weight-bank pc)) (q i))
          (:instance s14-any-unwritten-array-survives-a-real-m1-plan
            (addr (list :x i)) (plan (take 27 (tp-layer ell pos)))
            (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-any-unwritten-array-survives-a-real-m1-plan
            (addr (list :x i)) (plan (take 14 (nthcdr 28 (tp-layer ell pos))))
            (ram (s14-m1-layer-state 28 ell pos (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
          (:instance m5d-run-plan-append
            (a (take 28 (tp-layer ell pos))) (b (take 14 (nthcdr 28 (tp-layer ell pos))))
            (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-residual-weight-bank s14-stage-projection s14-reached-rms-entry
                     s14-m1-layer-state s14-plan-does-not-write-bank s14-body-does-not-write-bank
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nthcdr)
                    (tp-run-plan signed-byte-p s14-dot-scan s14-project-terms))
    :do-not-induct t))))

(local
 (defthmd m5d-residual-row-has-the-two-original-a16-sources
  (let* ((rom (stories260k-fixed-rom))
         (cut (+ 3 (car (s14-stage-projection (m5d-residual-weight-bank pc)))))
         (entry (s14-m1-layer-state cut ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))
         (ram (s14-reference-span (* 2 i) 0 (s14-residual-block ell pos) entry rom tape)))
    (implies (and (member-equal pc '(57 58 88 89))
                  (natp i) (< i 64) (natp ell) (< ell 5) (natp pos) (< pos 128))
      (and (signed-byte-p 16 (tp-read (list :x i) ram rom tape))
           (signed-byte-p 16 (tp-read (list :out i) ram rom tape)))))
  :hints (("Goal"
    :use (m5d-residual-entry-x-and-out-have-the-trained-a16-width
          (:instance s14-reference-residual-span-equals-ordered-rows
            (n i) (i 0) (rom (stories260k-fixed-rom))
            (ram (s14-m1-layer-state (+ 3 (car (s14-stage-projection (m5d-residual-weight-bank pc)))) ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
          (:instance s14-residual-rows-saturate-precisely-the-coordinates-they-visit
            (n i) (i 0) (q i) (rom (stories260k-fixed-rom))
            (ram (s14-m1-layer-state (+ 3 (car (s14-stage-projection (m5d-residual-weight-bank pc)))) ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))))
    :in-theory (disable signed-byte-p)
    :do-not-induct t))))

(local
 (defthmd m5d-residual-add-and-sat-scalar-transactions-fit
  (let* ((bl (s14-residual-block ell pos))
         (ram (s14-reference-span off (* 2 i) bl row rom tape))
         (tx (tp-transaction (tp-decode bl (+ (* 2 i) off)) ram rom tape)))
    (implies (and (natp off) (< off 2) (natp i)
                  (signed-byte-p 16 (tp-read (list :x i) row rom tape))
                  (signed-byte-p 16 (tp-read (list :out i) row rom tape)))
      (m5d-original-scalar-transaction-fits tx)))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1))
    :use ((:instance s14-row-major-digits (r i) (cols 2) (j 0))
          (:instance s14-row-major-digits (r i) (cols 2) (j 1)))
    :expand ((:free (idx bl st) (s14-reference-span 1 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 0 idx bl st rom tape)))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     s14-residual-block tp-block tp-decode tp-loop-env tp-product tp-transaction
                     tp-address tp-args tp-index tp-indices tp-get tp-value
                     m5d-read-a-scalar-after-an-original-write signed-byte-p integer-range-p)
                    (floor mod))
    :do-not-induct t))))

(defthmd m5d-fitted-residual-scalar-transactions-fit
  (implies (and (member-equal pc '(57 58 88 89))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-scalar-residual-site-coordinates m5d-residual-row-has-the-two-original-a16-sources
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (index (m5d-pc-index pc ell pos i j k)) (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 2 i)) (m (m5d-within-block pc)) (i 0) (block (s14-residual-block ell pos))
            (rom (stories260k-fixed-rom))
            (ram (s14-m1-layer-state (+ 3 (car (s14-stage-projection (m5d-residual-weight-bank pc)))) ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)))
          (:instance m5d-residual-add-and-sat-scalar-transactions-fit
            (off (m5d-within-block pc)) (rom (stories260k-fixed-rom))
            (row (s14-reference-span (* 2 i) 0 (s14-residual-block ell pos)
                   (s14-m1-layer-state (+ 3 (car (s14-stage-projection (m5d-residual-weight-bank pc)))) ell pos
                     (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-fitted-prefix-transaction s14-m1-layer-state)
                    (m5d-pc-index m5d-within-block signed-byte-p take))
    :do-not-induct t)))
