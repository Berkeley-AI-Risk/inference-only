(in-package "SV")

(include-book "projection-metadata-auth-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-metadata-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(local (defun fq468-checked-metadata-word-exponents-p (count word)
  (if (zp count)
      t
    (let* ((slot (1- count))
           (exponent (logext 8 (loghead 8 (fq468-projection-metadata-record word slot)))))
      (and (<= -14 exponent) (<= exponent 0)
           (fq468-checked-metadata-word-exponents-p slot word))))))

(local (defun fq468-checked-metadata-exponents-p (words)
  (if (endp words)
      t
    (and (fq468-checked-metadata-word-exponents-p 8 (car words))
         (fq468-checked-metadata-exponents-p (cdr words))))))

(local (defthm fq468-pinned-projection-exponents-pass-the-range-check
  (and (equal (len *fq468-pinned-projection-metadata-words*) 1824)
       (fq468-checked-metadata-exponents-p *fq468-pinned-projection-metadata-words*))
  :hints (("Goal" :in-theory (union-theories
                              (theory 'minimal-theory)
                              '((:e len) (:e fq468-checked-metadata-exponents-p)))))
  :rule-classes nil))

(local (defthm fq468-metadata-exponent-check-covers-each-word
  (implies (and (natp offset) (< offset (len words))
                (fq468-checked-metadata-exponents-p words))
           (fq468-checked-metadata-word-exponents-p 8 (nth offset words)))
  :hints (("Goal" :induct (nth offset words)
           :in-theory (e/d (nth fq468-checked-metadata-exponents-p) (fq468-checked-metadata-word-exponents-p))))
  :rule-classes nil))

(local (defthm fq468-metadata-exponent-check-covers-each-slot
  (let ((exponent (logext 8 (loghead 8 (fq468-projection-metadata-record word slot)))))
    (implies (and (natp slot) (< slot count) (natp count)
                  (fq468-checked-metadata-word-exponents-p count word))
             (and (<= -14 exponent) (<= exponent 0))))
  :hints (("Goal" :induct (fq468-checked-metadata-word-exponents-p count word)
           :in-theory (e/d (fq468-checked-metadata-word-exponents-p)
                           (fq468-projection-metadata-record loghead logext))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-pinned-projection-word-exponent-is-bounded
  (let* ((word (nth offset *fq468-pinned-projection-metadata-words*))
         (exponent (logext 8 (loghead 8 (fq468-projection-metadata-record word slot)))))
    (implies (and (natp offset) (< offset 1824) (natp slot) (< slot 8))
             (and (<= -14 exponent) (<= exponent 0))))
  :hints (("Goal"
           :use (fq468-pinned-projection-exponents-pass-the-range-check
                 (:instance fq468-metadata-exponent-check-covers-each-word
                   (words *fq468-pinned-projection-metadata-words*))
                 (:instance fq468-metadata-exponent-check-covers-each-slot
                   (count 8) (word (nth offset *fq468-pinned-projection-metadata-words*))))
           :in-theory (disable fq468-checked-metadata-word-exponents-p fq468-checked-metadata-exponents-p
                               fq468-projection-metadata-record nth loghead logext)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-layer-projection-metadata-base-is-in-the-checked-image-region
  (implies (and (fq468-fixed-projection-descriptor-p layer job group) (not (equal job 7)))
           (let ((base (fq468-fixed-projection-meta-base layer job group)))
             (and (natp base) (<= 211920 base) (<= (+ base 8) 213744))))
  :hints (("Goal" :in-theory (enable fq468-fixed-projection-descriptor-p fq468-fixed-projection-groups
                                    fq468-fixed-projection-meta-base)))
  :rule-classes nil))

(local (fgl::def-fgl-thm fq468-model-metadata-lane-has-eight-word-and-slot-coordinates
  :hyp (unsigned-byte-p 6 lane)
  :concl (and (natp (logtail 3 lane)) (< (logtail 3 lane) 8)
              (natp (loghead 3 lane)) (< (loghead 3 lane) 8))
  :rule-classes nil))

(defthm fq468-pinned-layer-projection-metadata-bounds-every-model-row-exponent
  (let* ((base (fq468-fixed-projection-meta-base layer job group))
         (exponent (acl2::ssv-meta-exponent (acl2::ssv-region image base 8) lane)))
    (implies (and (fq468-fixed-projection-descriptor-p layer job group) (not (equal job 7))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (unsigned-byte-p 6 lane))
             (and (integerp exponent) (<= -14 exponent) (<= exponent 0))))
  :hints (("Goal"
           :use (fq468-layer-projection-metadata-base-is-in-the-checked-image-region
                 fq468-model-metadata-lane-has-eight-word-and-slot-coordinates
                 (:instance fq468-projection-model-word-record-decodes-the-packed-metadata-fields
                   (base (fq468-fixed-projection-meta-base layer job group)))
                 (:instance fq468-projection-image-agreement-selects-the-pinned-word
                   (address (+ (fq468-fixed-projection-meta-base layer job group) (logtail 3 lane))))
                 (:instance fq468-pinned-projection-word-exponent-is-bounded
                   (offset (- (+ (fq468-fixed-projection-meta-base layer job group) (logtail 3 lane)) 211920))
                   (slot (loghead 3 lane))))
           :in-theory (e/d (fq468-projection-image-metadata-agrees)
                           (fq468-fixed-projection-descriptor-p fq468-fixed-projection-meta-base
                            fq468-projection-metadata-record qpw-wordsp acl2::ssv-region
                            acl2::ssv-meta-exponent acl2::ssv-meta-multiplier logext loghead logtail take nthcdr nth))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-model-normalizer-upper-search-stays-between-minus-32-and-32
  (let ((exponent (acl2::ssv-exponent-up values exps start)))
    (implies (<= -32 start)
             (and (integerp exponent) (<= -32 exponent) (<= exponent 32))))
  :hints (("Goal" :induct (acl2::ssv-exponent-up values exps start)
           :in-theory (e/d (acl2::ssv-exponent-up) (acl2::ssv-fits))))))

(local (defthm fq468-model-normalizer-lower-search-stays-between-minus-32-and-32
  (let ((exponent (acl2::ssv-exponent-down values exps start)))
    (implies (and (<= -32 start) (<= start 32))
             (and (integerp exponent) (<= -32 exponent) (<= exponent 32))))
  :hints (("Goal" :induct (acl2::ssv-exponent-down values exps start)
           :in-theory (e/d (acl2::ssv-exponent-down) (acl2::ssv-fits))))))

(local (defthm fq468-model-normalizer-selects-an-exponent-between-minus-32-and-32
  (let ((exponent (acl2::ssv-select-exponent values exps)))
    (and (integerp exponent) (<= -32 exponent) (<= exponent 32)))
  :hints (("Goal" :in-theory (e/d (acl2::ssv-select-exponent min max)
                                 (acl2::ssv-exponent-up acl2::ssv-exponent-down acl2::ssv-candidate))))))

(defthm fq468-model-rms-activation-exponent-is-between-minus-32-and-32
  (let ((exponent (car (acl2::ssv-rms-norm frame image))))
    (and (integerp exponent) (<= -32 exponent) (<= exponent 32)))
  :hints (("Goal"
           :in-theory (e/d (acl2::ssv-rms-norm acl2::ssv-normalize acl2::ssv-normalize-mixed)
                           (acl2::ssv-region acl2::ssv-gamma-products acl2::ssv-rms-unit
                            acl2::ssv-meta-multiplier acl2::ssv-meta-exponent
                            acl2::ssv-select-exponent acl2::ssv-mantissas acl2::ssv-repeat))))
  :rule-classes nil)

(defthm fq468-pinned-layer-projection-can-scale-every-modeled-rms-activation-exponent
  (let* ((base (fq468-fixed-projection-meta-base layer job group))
         (exponent (acl2::ssv-meta-exponent (acl2::ssv-region image base 8) lane))
         (input-exp (car (acl2::ssv-rms-norm frame image))))
    (implies (and (fq468-fixed-projection-descriptor-p layer job group) (not (equal job 7))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (unsigned-byte-p 6 lane))
             (signed-byte-p 8 (+ input-exp exponent -15))))
  :hints (("Goal"
           :use (fq468-pinned-layer-projection-metadata-bounds-every-model-row-exponent
                 fq468-model-rms-activation-exponent-is-between-minus-32-and-32)
           :in-theory (e/d (signed-byte-p integer-range-p)
                           (fq468-fixed-projection-descriptor-p fq468-fixed-projection-meta-base
                            qpw-wordsp fq468-projection-image-metadata-agrees
                            acl2::ssv-rms-norm acl2::ssv-meta-exponent acl2::ssv-region))
           :do-not-induct t))
  :rule-classes nil)
