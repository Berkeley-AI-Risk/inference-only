(in-package "SV")

(include-book "head-greedy-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-model-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-metadata-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-weight-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-fold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(defund fq468-head-image-has-pinned-tied-regions (image)
  (and (equal (take 40320 (nthcdr 171480 image)) *fq468-pinned-embedding-weight-words*)
       (equal (take 504 (nthcdr 213744 image)) *fq468-pinned-embedding-metadata-words*)))

(defund fq468-head-pinned-metadata-group (group)
  (acl2::ssv-region *fq468-pinned-embedding-metadata-words* (* 8 group) 8))

(defund fq468-head-pinned-weight-group (group)
  (acl2::ssv-region *fq468-pinned-embedding-weight-words* (* 640 group) 640))

(local
 (defun fq468-head-model-slice-induct (offset size words)
   (if (zp offset) (cons size words)
     (fq468-head-model-slice-induct (1- offset) (1- size) (cdr words)))))

(local
 (defthm fq468-head-model-slice-inside-a-pinned-region
   (implies (and (natp offset) (natp size) (natp width) (<= (+ offset width) size))
            (equal (take width (nthcdr offset (take size words)))
                   (take width (nthcdr offset words))))
   :hints (("Goal" :induct (fq468-head-model-slice-induct offset size words)
            :in-theory (enable take nthcdr)))))

(local
 (defthm fq468-head-model-group-is-in-both-pinned-regions
   (implies (and (natp group) (< group 63))
            (and (natp (* 640 group)) (<= (+ (* 640 group) 640) 40320)
                 (natp (* 8 group)) (<= (+ (* 8 group) 8) 504)))
   :rule-classes nil))

(defthm fq468-head-group-regions-are-the-pinned-tied-weights-and-metadata
  (implies (and (natp group) (< group 63) (fq468-head-image-has-pinned-tied-regions image))
           (and (equal (acl2::ssv-region image (fq468-fixed-projection-weight-base 7 7 group) 640)
                       (fq468-head-pinned-weight-group group))
                (equal (fq468-head-model-group-metadata group image)
                       (fq468-head-pinned-metadata-group group))))
  :hints (("Goal"
           :use (fq468-head-model-group-is-in-both-pinned-regions
                 (:instance fq468-head-model-slice-inside-a-pinned-region
                            (offset (* 640 group)) (size 40320) (width 640) (words (nthcdr 171480 image)))
                 (:instance fq468-head-model-slice-inside-a-pinned-region
                            (offset (* 8 group)) (size 504) (width 8) (words (nthcdr 213744 image))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(fq468-head-image-has-pinned-tied-regions fq468-head-pinned-weight-group
                         fq468-head-pinned-metadata-group fq468-head-model-group-metadata
                         fq468-fixed-projection-weight-base fq468-fixed-projection-meta-base
                         acl2::ssv-region acl2::nthcdr-of-nthcdr acl2::commutativity-of-+
                         acl2::associativity-of-+ acl2::fold-consts-in-+
                         acl2::nfix-when-natp (:executable-counterpart nfix)
                         (:executable-counterpart natp) (:executable-counterpart binary-+)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-indexed-word-inside-a-tied-region
   (implies (and (natp base) (natp offset) (natp size) (< offset size))
            (equal (nth offset (take size (nthcdr base image)))
                   (nth (+ base offset) image)))
   :hints (("Goal" :in-theory (enable acl2::nth-of-take acl2::nth-of-nthcdr)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-head-addressed-weight-word-is-the-pinned-model-word
  (let ((address (+ (fq468-fixed-projection-weight-base 7 7 group) index)))
    (implies (and (natp group) (< group 63) (natp index) (< index 640)
                  (fq468-head-image-has-pinned-tied-regions image))
             (equal (nth address image)
                    (nth (+ (* 640 group) index) *fq468-pinned-embedding-weight-words*))))
  :hints (("Goal" :use ((:instance fq468-head-indexed-word-inside-a-tied-region
                                   (base 171480) (size 40320) (offset (+ (* 640 group) index))))
           :in-theory (e/d (fq468-head-image-has-pinned-tied-regions fq468-fixed-projection-weight-base)
                           (nth take nthcdr))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-addressed-metadata-word-is-the-pinned-rom-value
  (let ((address (+ (fq468-fixed-projection-meta-base 7 7 group) index)))
    (implies (and (natp group) (< group 63) (natp index) (< index 8)
                  (fq468-head-image-has-pinned-tied-regions image))
             (equal (fq468-auth-expand-metadata 8 (fq468-auth-metadata-cell (- address 211920)))
                    (nth address image))))
  :hints (("Goal" :use ((:instance fq468-head-indexed-word-inside-a-tied-region
                                   (base 213744) (size 504) (offset (+ (* 8 group) index)))
                         (:instance fq468-guarded-metadata-rom-decodes-the-pinned-embedding-word
                                    (word (+ (fq468-fixed-projection-meta-base 7 7 group) index))))
           :in-theory (e/d (fq468-head-image-has-pinned-tied-regions fq468-fixed-projection-meta-base)
                           (fq468-auth-expand-metadata fq468-auth-metadata-cell nth take nthcdr))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-pinned-weight-lanes-exclude-the-reserved-w10-code
  (let ((packed (acl2::ssv-region image (fq468-fixed-projection-weight-base 7 7 group) 640)))
    (implies (and (natp group) (< group 63) (natp lane) (< lane 64)
                  (natp column) (< column 256) (fq468-head-image-has-pinned-tied-regions image))
             (not (equal (loghead 10 (logtail (* 10 lane) (acl2::ssv-stripe packed column))) 512))))
  :hints (("Goal" :use (fq468-head-group-regions-are-the-pinned-tied-weights-and-metadata
                         fq468-pinned-embedding-weight-coefficient-is-never-the-reserved-code)
           :in-theory (e/d (fq468-head-pinned-weight-group)
                           (fq468-head-image-has-pinned-tied-regions acl2::ssv-region
                            acl2::ssv-stripe fq468-fixed-projection-weight-base loghead logtail))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-head-metadata-lane-ok (lane lanes meta)
  (let ((exp (acl2::ssv-meta-exponent meta lane))
        (mult (acl2::ssv-meta-multiplier meta lane)))
    (and (equal (acl2::ssv-meta-padding meta lane) 0)
         (if (< lane lanes)
             (and (member-equal exp '(-10 -11 -12)) (< 0 mult) (< mult 32768))
           (and (equal exp 0) (equal mult 0))))))

(defun fq468-head-metadata-lanes-ok (count lanes meta)
  (if (zp count)
      t
    (and (fq468-head-metadata-lane-ok (1- count) lanes meta)
         (fq468-head-metadata-lanes-ok (1- count) lanes meta))))

(defun fq468-head-pinned-metadata-groups-ok (count)
  (if (zp count)
      t
    (let ((group (1- count)))
      (and (fq468-head-metadata-lanes-ok 64 (fq468-fixed-projection-lanes 7 group)
                                        (fq468-head-pinned-metadata-group group))
           (fq468-head-pinned-metadata-groups-ok group)))))

(defthm fq468-head-pinned-metadata-checks-every-real-row-and-zero-padding
  (and (fq468-head-pinned-metadata-groups-ok 63)
       (equal (acl2::ssv-meta-exponent (fq468-head-pinned-metadata-group 0) 0) -10))
  :hints (("Goal" :in-theory (enable (:e fq468-head-pinned-metadata-groups-ok)
                                     (:e fq468-head-pinned-metadata-group)
                                     (:e acl2::ssv-meta-exponent))))
  :rule-classes nil)

(local
 (defthm fq468-head-pinned-metadata-prefix-covers-each-group
   (implies (and (natp count) (natp group) (< group count)
                 (fq468-head-pinned-metadata-groups-ok count))
            (fq468-head-metadata-lanes-ok 64 (fq468-fixed-projection-lanes 7 group)
                                         (fq468-head-pinned-metadata-group group)))
   :hints (("Goal" :induct (fq468-head-pinned-metadata-groups-ok count)
            :in-theory (disable fq468-head-metadata-lanes-ok fq468-head-pinned-metadata-group
                                fq468-fixed-projection-lanes)))))

(local
 (defthm fq468-head-pinned-metadata-prefix-covers-each-lane
   (implies (and (natp count) (natp lane) (< lane count)
                 (fq468-head-metadata-lanes-ok count lanes meta))
            (fq468-head-metadata-lane-ok lane lanes meta))
   :hints (("Goal" :induct (fq468-head-metadata-lanes-ok count lanes meta)
            :in-theory (disable fq468-head-metadata-lane-ok)))))

(defthm fq468-head-authenticated-group-has-legal-metadata-at-every-lane
  (implies (and (natp group) (< group 63) (natp lane) (< lane 64)
                (fq468-head-image-has-pinned-tied-regions image))
           (fq468-head-metadata-lane-ok lane (fq468-fixed-projection-lanes 7 group)
                                        (fq468-head-model-group-metadata group image)))
  :hints (("Goal" :use (fq468-head-group-regions-are-the-pinned-tied-weights-and-metadata
                         fq468-head-pinned-metadata-checks-every-real-row-and-zero-padding
                         (:instance fq468-head-pinned-metadata-prefix-covers-each-group (count 63))
                         (:instance fq468-head-pinned-metadata-prefix-covers-each-lane (count 64)
                                    (lanes (fq468-fixed-projection-lanes 7 group))
                                    (meta (fq468-head-pinned-metadata-group group))))
           :in-theory (disable fq468-head-metadata-lane-ok fq468-head-metadata-lanes-ok
                               fq468-head-pinned-metadata-groups-ok fq468-head-pinned-metadata-group
                               fq468-head-image-has-pinned-tied-regions
                               fq468-head-model-group-metadata fq468-fixed-projection-lanes)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-model-row-is-legal-for-the-exact-selector
  (let* ((meta (fq468-head-model-group-metadata group image))
         (absolute (+ (* 64 group) lane))
         (row (nth absolute (fq468-head-model-logits xs input-exp image)))
         (source (fq468-head-model-source-exp lane input-exp meta))
         (basis (fq468-head-model-basis input-exp)))
    (implies (and (natp group) (< group 63) (natp lane) (< lane 64)
                  (< lane (fq468-fixed-projection-lanes 7 group))
                  (signed-byte-p 8 input-exp) (<= -101 input-exp)
                  (fq468-head-image-has-pinned-tied-regions image))
             (and (signed-byte-p 8 source)
                  (equal (logext 8 (hc-tuple-exp row)) source)
                  (hc-in-order-row row absolute basis))))
  :hints (("Goal" :use (fq468-head-model-vocabulary-index-selects-the-group-logit
                         fq468-head-authenticated-group-has-legal-metadata-at-every-lane)
           :in-theory (e/d (fq468-head-model-logit fq468-head-model-source-exp fq468-head-model-basis
                            fq468-head-metadata-lane-ok hc-in-order-row hc-exponent-qualifies
                            signed-byte-p integer-range-p acl2::logext-identity)
                           (fq468-head-model-logits fq468-head-model-group-metadata
                            fq468-head-image-has-pinned-tied-regions fq468-fixed-projection-lanes
                            acl2::ssv-meta-exponent acl2::ssv-meta-multiplier acl2::ssv-meta-padding
                            loghead logext nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-first-row-sets-the-reference-basis
  (implies (and (signed-byte-p 8 input-exp) (<= -101 input-exp)
                (fq468-head-image-has-pinned-tied-regions image))
           (equal (logext 8 (hc-tuple-exp (nth 0 (fq468-head-model-logits xs input-exp image))))
                  (fq468-head-model-basis input-exp)))
  :hints (("Goal" :use ((:instance fq468-head-model-row-is-legal-for-the-exact-selector (group 0) (lane 0))
                         (:instance fq468-head-group-regions-are-the-pinned-tied-weights-and-metadata (group 0))
                         fq468-head-pinned-metadata-checks-every-real-row-and-zero-padding)
           :in-theory (e/d (fq468-head-model-source-exp fq468-head-model-basis
                            fq468-fixed-projection-lanes fq468-fixed-projection-groups)
                           (fq468-head-model-logits fq468-head-pinned-metadata-group
                            fq468-head-model-group-metadata fq468-head-image-has-pinned-tied-regions
                            fq468-head-pinned-metadata-groups-ok acl2::ssv-meta-exponent
                            hc-in-order-row logext nth))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-vocabulary-index-splits-into-a-legal-group-and-lane
   (let ((group (logtail 6 rank)) (lane (loghead 6 rank)))
     (implies (and (natp rank) (< rank 4019))
              (and (natp group) (< group 63) (natp lane) (< lane 64)
                   (< lane (fq468-fixed-projection-lanes 7 group))
                   (equal (+ (* 64 group) lane) rank))))
   :hints (("Goal" :use ((:instance acl2::logapp-loghead-logtail (acl2::size 6) (i rank))
                          (:instance bitops::unsigned-byte-p-of-loghead
                                     (acl2::size 6) (acl2::size1 6) (i rank)))
            :in-theory (e/d (logapp fq468-fixed-projection-lanes fq468-fixed-projection-groups
                            unsigned-byte-p integer-range-p)
                            (loghead logtail))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-head-model-logit-is-in-order-at-every-vocabulary-index
  (implies (and (natp rank) (< rank 4019) (signed-byte-p 8 input-exp) (<= -101 input-exp)
                (fq468-head-image-has-pinned-tied-regions image))
           (hc-in-order-row (nth rank (fq468-head-model-logits xs input-exp image))
                            rank (fq468-head-model-basis input-exp)))
  :hints (("Goal" :use (fq468-head-vocabulary-index-splits-into-a-legal-group-and-lane
                         (:instance fq468-head-model-row-is-legal-for-the-exact-selector
                                    (group (logtail 6 rank)) (lane (loghead 6 rank))))
           :in-theory (disable fq468-head-image-has-pinned-tied-regions loghead logtail nth
                               fq468-head-model-logits hc-in-order-row)
           :do-not-induct t))
  :rule-classes nil)
