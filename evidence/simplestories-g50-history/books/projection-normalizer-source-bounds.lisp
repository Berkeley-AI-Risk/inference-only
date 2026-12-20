(in-package "SV")

(include-book "projection-normalizer-model-slots" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-metadata-exponent-domain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "nrm-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-source-exponent-p (exp)
  (and (integerp exp) (<= -61 exp) (<= exp 17)))

(local (defun fq468-projection-model-exponents-bounded-p (records)
  (if (endp records)
      t
    (and (fq468-projection-source-exponent-p (caddar records))
         (fq468-projection-model-exponents-bounded-p (cdr records))))))

(local (defthm fq468-projection-bounded-model-exponents-append
  (equal (fq468-projection-model-exponents-bounded-p (append a b))
         (and (fq468-projection-model-exponents-bounded-p a)
              (fq468-projection-model-exponents-bounded-p b)))))

(local (defthm fq468-projection-job-labels-do-not-change-exponent-bounds
  (equal (fq468-projection-model-exponents-bounded-p
          (fq468-projection-label-job-rows records base total))
         (fq468-projection-model-exponents-bounded-p records))
  :hints (("Goal" :induct (fq468-projection-model-exponents-bounded-p records)
           :in-theory (enable fq468-projection-label-job-rows
                              fq468-projection-label-job-row)))))

(local (defun fq468-projection-nth-exponent-induction (i row)
  (if (zp i)
      row
    (fq468-projection-nth-exponent-induction (1- i) (+ 1 row)))))

(local (defthm fq468-projection-group-exponent-at-the-scalar-index
  (implies (and (natp i) (natp row) (< (+ i row) 64))
           (equal (nth i (acl2::ssv-group-exponents input-exp meta row))
                  (+ input-exp (acl2::ssv-meta-exponent meta (+ i row)) -15)))
  :hints (("Goal" :induct (fq468-projection-nth-exponent-induction i row)
           :in-theory (e/d (acl2::ssv-group-exponents nth) (acl2::ssv-meta-exponent))
           :do-not '(generalize eliminate-destructors)))))

(local (defthm fq468-projection-one-model-record-has-a-bounded-source-exponent
  (let ((meta (acl2::ssv-region image (fq468-fixed-projection-meta-base layer job group) 8)))
    (implies (and (fq468-fixed-projection-descriptor-p layer job group) (not (equal job 7))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (natp lane) (< lane 64) (integerp input-exp) (<= -32 input-exp) (<= input-exp 32))
             (fq468-projection-source-exponent-p
              (caddr (fq468-projection-model-row-record lane xs stripes meta input-exp)))))
  :hints (("Goal"
           :use (fq468-pinned-layer-projection-metadata-bounds-every-model-row-exponent
                 (:instance fq468-projection-group-exponent-at-the-scalar-index
                   (i lane) (row 0)
                   (meta (acl2::ssv-region image (fq468-fixed-projection-meta-base layer job group) 8))))
           :in-theory (e/d (fq468-projection-source-exponent-p fq468-projection-model-row-record
                            unsigned-byte-p)
                           (qpw-wordsp fq468-projection-image-metadata-agrees
                            fq468-fixed-projection-descriptor-p fq468-fixed-projection-meta-base
                            fq468-projection-group-exponent-at-the-scalar-index
                            acl2::ssv-group-exponents acl2::ssv-meta-exponent acl2::ssv-region nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-model-records-concatenate
  (equal (fq468-projection-model-row-records (append a b) xs stripes meta input-exp)
         (append (fq468-projection-model-row-records a xs stripes meta input-exp)
                 (fq468-projection-model-row-records b xs stripes meta input-exp)))
  :hints (("Goal" :induct (append a b)
           :in-theory (e/d (fq468-projection-model-row-records)
                           (fq468-projection-model-row-record))))))

(local (defthm fq468-projection-model-group-has-bounded-source-exponents
  (let ((meta (acl2::ssv-region image (fq468-fixed-projection-meta-base layer job group) 8)))
    (implies (and (fq468-fixed-projection-descriptor-p layer job group) (not (equal job 7))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (natp count) (<= count 64) (integerp input-exp) (<= -32 input-exp) (<= input-exp 32))
             (fq468-projection-model-exponents-bounded-p
              (fq468-projection-model-row-records (fq468-projection-emit-row-prefix count)
                                                 xs stripes meta input-exp))))
  :hints (("Goal"
           :induct (fq468-projection-emit-row-prefix count)
           :in-theory (e/d (fq468-projection-emit-row-prefix fq468-projection-model-row-records)
                           (fq468-projection-source-exponent-p fq468-projection-model-row-record
                            qpw-wordsp fq468-projection-image-metadata-agrees
                            fq468-fixed-projection-meta-base acl2::ssv-region))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-one-model-record-has-a-bounded-source-exponent
                    (lane (1- count))))
           :do-not-induct t))
  :rule-classes nil))

(local (defun fq468-projection-qkv-source-bounds-induction (schedule group base)
  (if (endp schedule)
      (list group base)
    (fq468-projection-qkv-source-bounds-induction (cdr schedule) (+ 1 group) (+ 64 base)))))

(local (defthm fq468-projection-model-frame-has-bounded-source-exponents
  (let ((groups (fq468-qkv-native-frame-groups schedule layer job group image)))
    (implies (and (natp group) (<= (+ group (len schedule)) (fq468-fixed-projection-groups job))
                  (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32))
             (fq468-projection-model-exponents-bounded-p
              (fq468-projection-frame-model-rows groups base total xs input-exp))))
  :hints (("Goal"
           :induct (fq468-projection-qkv-source-bounds-induction schedule group base)
           :in-theory (e/d (fq468-projection-frame-model-group fq468-fixed-projection-descriptor-p
                            fq468-projection-frame-model-rows fq468-qkv-native-frame-groups)
                           (fq468-projection-model-row-records fq468-projection-label-job-rows
                            fq468-projection-emit-row-prefix
                            (:executable-counterpart fq468-projection-emit-row-prefix)
                            qpw-wordsp fq468-projection-image-metadata-agrees
                            acl2::ssv-region acl2::ssv-stripes
                            fq468-fixed-projection-meta-base fq468-fixed-projection-weight-base))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-model-group-has-bounded-source-exponents
                    (count 64)
                    (stripes (acl2::ssv-stripes image (fq468-fixed-projection-weight-base layer job group)))))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-packing-preserves-a-bounded-source-exponent
  (implies (fq468-projection-source-exponent-p (caddr record))
           (equal (acl2::nrm-record-exponent (fq468-projection-packed-input-record record))
                  (caddr record)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-source-exponent-p fq468-projection-packed-input-record
                            acl2::nrm-record-exponent bitops::logtail-of-logapp-split
                            bitops::cancel-loghead-under-logext acl2::logext-identity
                            signed-byte-p integer-range-p)
                           (loghead logtail logext logapp))))))

(local (defthm fq468-projection-latest-modeled-word-keeps-its-exponent-in-range
  (implies (and (fq468-projection-model-exponents-bounded-p records)
                (fq468-projection-latest-input-word records slot))
           (fq468-projection-source-exponent-p
            (acl2::nrm-record-exponent (fq468-projection-latest-input-word records slot))))
  :hints (("Goal" :induct (fq468-projection-latest-input-word records slot)
           :in-theory (e/d (fq468-projection-latest-input-word)
                           (fq468-projection-source-exponent-p fq468-projection-packed-input-record
                            acl2::nrm-record-exponent))
           :do-not '(generalize eliminate-destructors)))))

(defthm fq468-qkv-each-fixed-model-word-has-a-bounded-source-exponent
  (let* ((total (if (equal job 0) 256 128))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp)))
    (implies (and (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (natp slot) (< slot total))
             (fq468-projection-source-exponent-p
              (acl2::nrm-record-exponent (fq468-projection-latest-input-word records slot)))))
  :hints (("Goal"
           :use (fq468-qkv-every-fixed-model-slot-has-a-packed-input-word
                 (:instance fq468-projection-model-frame-has-bounded-source-exponents
                    (group 0) (base 0) (total (if (equal job 0) 256 128))))
           :in-theory (disable fq468-qkv-native-frame-groups fq468-projection-frame-model-rows
                               fq468-projection-latest-input-word acl2::nrm-record-exponent
                               fq468-projection-source-exponent-p fq468-projection-model-exponents-bounded-p
                               qpw-wordsp fq468-projection-image-metadata-agrees)
           :do-not-induct t))
  :rule-classes nil)
