(in-package "SV")

(include-book "projection-group-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-row-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-head-model-weight-stripes (group image)
  (acl2::ssv-stripes image (fq468-fixed-projection-weight-base 7 7 group)))

(defund fq468-head-model-group-metadata (group image)
  (acl2::ssv-region image (fq468-fixed-projection-meta-base 7 7 group) 8))

(defund fq468-head-model-score (lane xs stripes meta)
  (* (acl2::ssv-dot xs stripes lane) (acl2::ssv-meta-multiplier meta lane)))

(defund fq468-head-model-source-exp (lane input-exp meta)
  (+ input-exp (acl2::ssv-meta-exponent meta lane) -15))

(defund fq468-head-model-logit (group lane xs input-exp stripes meta)
  (list (+ (* 64 group) lane)
        (loghead 50 (fq468-head-model-score lane xs stripes meta))
        (loghead 8 (fq468-head-model-source-exp lane input-exp meta))))

(defun fq468-head-model-lanes (remaining lane group xs input-exp stripes meta)
  (if (zp remaining)
      nil
    (cons (fq468-head-model-logit group lane xs input-exp stripes meta)
          (fq468-head-model-lanes (1- remaining) (+ 1 lane) group xs input-exp stripes meta))))

(defund fq468-head-model-group (group xs input-exp image)
  (fq468-head-model-lanes (fq468-fixed-projection-lanes 7 group) 0 group xs input-exp
                        (fq468-head-model-weight-stripes group image)
                        (fq468-head-model-group-metadata group image)))

(defun fq468-head-model-groups (group xs input-exp image)
  (declare (xargs :measure (nfix (- 63 (nfix group)))))
  (if (zp (- 63 (nfix group)))
      nil
    (append (fq468-head-model-group (nfix group) xs input-exp image)
            (fq468-head-model-groups (+ 1 (nfix group)) xs input-exp image))))

(defund fq468-head-model-logits (xs input-exp image)
  (fq468-head-model-groups 0 xs input-exp image))

(local
 (defthm fq468-head-model-lanes-have-the-requested-length
   (implies (natp remaining)
            (equal (len (fq468-head-model-lanes remaining lane group xs input-exp stripes meta))
                   remaining))
   :hints (("Goal" :induct (fq468-head-model-lanes remaining lane group xs input-exp stripes meta)))))

(local
 (defun fq468-head-model-lane-offset-induct (offset remaining lane)
   (if (or (zp offset) (zp remaining))
       lane
     (fq468-head-model-lane-offset-induct (1- offset) (1- remaining) (+ 1 lane)))))

(local
 (defthm fq468-head-model-lanes-have-the-addressed-row
   (implies (and (natp lane) (natp offset) (natp remaining) (< offset remaining))
            (equal (nth offset (fq468-head-model-lanes remaining lane group xs input-exp stripes meta))
                   (fq468-head-model-logit group (+ lane offset) xs input-exp stripes meta)))
   :hints (("Goal" :induct (fq468-head-model-lane-offset-induct offset remaining lane)
            :in-theory (disable fq468-head-model-logit)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/1"
            :expand ((fq468-head-model-lanes remaining lane group xs input-exp stripes meta))))))

(defthm fq468-head-model-group-has-exactly-its-legal-lanes
  (implies (and (natp group) (< group 63))
           (equal (len (fq468-head-model-group group xs input-exp image))
                  (if (equal group 62) 51 64)))
  :hints (("Goal" :in-theory (enable fq468-head-model-group fq468-fixed-projection-lanes
                                     fq468-fixed-projection-groups))))

(defthm fq468-head-model-group-preserves-each-indexed-logit
  (implies (and (natp group) (< group 63) (natp lane)
                (< lane (fq468-fixed-projection-lanes 7 group)))
           (equal (nth lane (fq468-head-model-group group xs input-exp image))
                  (fq468-head-model-logit group lane xs input-exp
                                         (fq468-head-model-weight-stripes group image)
                                         (fq468-head-model-group-metadata group image))))
  :hints (("Goal" :in-theory (e/d (fq468-head-model-group)
                                  (fq468-head-model-lanes nth)))))

(local
 (defthm fq468-head-model-suffix-has-the-remaining-vocabulary
   (implies (and (natp group) (< group 63))
            (equal (len (fq468-head-model-groups group xs input-exp image))
                   (- 4019 (* 64 group))))
   :hints (("Goal" :induct (fq468-head-model-groups group xs input-exp image)
            :in-theory (disable fq468-head-model-group)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2" :cases ((equal group 62))
            :expand ((fq468-head-model-groups 63 xs input-exp image))))))

(defthm fq468-head-model-has-exactly-4019-rows
  (equal (len (fq468-head-model-logits xs input-exp image)) 4019)
  :hints (("Goal" :in-theory (e/d (fq468-head-model-logits)
                                  (fq468-head-model-groups)))))

(local
 (defthm fq468-head-model-suffix-selects-the-watched-group-and-lane
   (implies (and (natp start) (natp group) (<= start group) (< group 63)
                 (natp lane) (< lane (fq468-fixed-projection-lanes 7 group)))
            (equal (nth (+ (* 64 (- group start)) lane)
                        (fq468-head-model-groups start xs input-exp image))
                   (nth lane (fq468-head-model-group group xs input-exp image))))
   :hints (("Goal" :induct (fq468-head-model-groups start xs input-exp image)
            :in-theory (e/d (fq468-fixed-projection-lanes fq468-fixed-projection-groups)
                            (fq468-head-model-group nth))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2" :cases ((equal start group))))))

(defthm fq468-head-model-vocabulary-index-selects-the-group-logit
  (implies (and (natp group) (< group 63) (natp lane)
                (< lane (fq468-fixed-projection-lanes 7 group)))
           (equal (nth (+ (* 64 group) lane) (fq468-head-model-logits xs input-exp image))
                  (fq468-head-model-logit group lane xs input-exp
                                         (fq468-head-model-weight-stripes group image)
                                         (fq468-head-model-group-metadata group image))))
  :hints (("Goal" :use ((:instance fq468-head-model-suffix-selects-the-watched-group-and-lane (start 0))
                         fq468-head-model-group-preserves-each-indexed-logit)
           :in-theory (e/d (fq468-head-model-logits)
                           (fq468-head-model-groups fq468-head-model-group nth))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-model-multiplier-is-u16
   (unsigned-byte-p 16 (acl2::ssv-meta-multiplier meta lane))
   :hints (("Goal" :in-theory (enable acl2::ssv-meta-multiplier acl2::ssv-bits)))
   :rule-classes nil))

(local
 (defthm fq468-head-model-lane-packs-an-exact-signed-mantissa
   (implies (and (equal (len xs) 256) (fq468-projection-a16-list-p xs))
            (signed-byte-p 50 (fq468-head-model-score lane xs stripes meta)))
   :hints (("Goal" :use (fq468-head-model-multiplier-is-u16
                         (:instance fq468-projection-first-to-last-commits-equal-the-model-dot
                                    (row lane) (stale 0)))
            :in-theory (e/d (fq468-head-model-score fq468-projection-prefix-bound
                             signed-byte-p unsigned-byte-p integer-range-p)
                            (fq468-projection-commit-row acl2::ssv-dot acl2::ssv-meta-multiplier))
            :nonlinearp t
            :do-not-induct t))))

(defthm fq468-head-model-logit-recovers-the-raw-scaled-dot
  (implies (and (equal (len xs) 256) (fq468-projection-a16-list-p xs))
           (equal (logext 50 (cadr (fq468-head-model-logit group lane xs input-exp stripes meta)))
                  (fq468-head-model-score lane xs stripes meta)))
  :hints (("Goal" :use fq468-head-model-lane-packs-an-exact-signed-mantissa
           :in-theory (e/d (fq468-head-model-logit acl2::logext-identity)
                           (fq468-head-model-score logext loghead))))
  :rule-classes nil)
