(in-package "SV")
(include-book "sampler-draw-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-target-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-mass-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-cdf-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampler-result-of-extracted-stages (words maximum lo hi)
  (mv-let (masses total) (s03-sampler-ordered-mass-scan words maximum 0 0)
    (let* ((draw (s03-sampler-draw-from-two-source-clocks lo hi))
           (target (car (s03-sampler-product-run 64 (list 0 draw 0 7) total))))
      (s03-sampler-cross-rows masses 0 target 0 0))))

(local (defthm s03-reference-score-list-length
  (equal (len (s03-signed-score-words words)) (len words))))

(local (defthm s03-reference-score-list-is-integer
  (integer-listp (s03-signed-score-words words))))

(defthmd s03-source-masses-have-a-valid-selection-target
  (let* ((scores (s03-signed-score-words words))
         (table acl2::*s03-source-sampling-image*)
         (masses (acl2::ts-masses scores (acl2::ts-maximum scores) table))
         (total (acl2::ts-total masses))
         (target (acl2::ts-target draw total)))
    (implies (and (equal (len words) 512) (unsigned-byte-p 64 draw))
      (and (equal (len masses) 512) (acl2::ts-q30-masses-p masses)
           (unsigned-byte-p 40 total) (unsigned-byte-p 40 target) (< target total))))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30
                 (:instance acl2::ts-mass-count-is-score-count
                            (acl2::scores (s03-signed-score-words words))
                            (acl2::best (acl2::ts-maximum (s03-signed-score-words words)))
                            (acl2::table acl2::*s03-source-sampling-image*))
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (s03-signed-score-words words))
                            (acl2::best (acl2::ts-maximum (s03-signed-score-words words)))
                            (acl2::table acl2::*s03-source-sampling-image*))
                 (:instance acl2::ts-512-score-masses-fit-the-fitted-sum
                            (acl2::scores (s03-signed-score-words words))
                            (acl2::best (acl2::ts-maximum (s03-signed-score-words words)))
                            (acl2::table acl2::*s03-source-sampling-image*))
                 (:instance acl2::ts-nonempty-integer-scores-have-positive-sampling-mass
                            (acl2::scores (s03-signed-score-words words))
                            (acl2::table acl2::*s03-source-sampling-image*))
                 (:instance acl2::ts-sampling-target-is-inside-total-mass
                            (acl2::word draw)
                            (acl2::total (acl2::ts-total
                                          (acl2::ts-masses (s03-signed-score-words words)
                                                           (acl2::ts-maximum (s03-signed-score-words words))
                                                           acl2::*s03-source-sampling-image*)))))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-signed-score-words acl2::ts-mass acl2::ts-masses acl2::ts-maximum
                            acl2::ts-total acl2::ts-target)))))

(defthm stories260k-fit03-extracted-sampler-stages-return-the-reference-token
  (implies (and (equal (len words) 512) (unsigned-byte-p 40 maximum)
                (s03-bounded-score-words-p words maximum)
                (equal (logext 40 maximum) (acl2::ts-maximum (s03-signed-score-words words)))
                (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (equal (s03-sampler-result-of-extracted-stages words maximum lo hi)
           (car (acl2::ts-sample (s03-signed-score-words words) acl2::*s03-source-sampling-image* (list lo hi)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-ordered-source-mass-steps-compute-reference-masses-and-total
                            (scores words) (row 0) (total 0))
                 stories260k-fit03-two-source-draw-clocks-produce-the-reference-random-word
                 (:instance s03-source-masses-have-a-valid-selection-target
                            (draw (acl2::ts-draw (list lo hi))))
                 (:instance stories260k-fit03-sixty-four-source-product-clocks-compute-the-sampling-target
                            (draw (acl2::ts-draw (list lo hi)))
                            (total (acl2::ts-total (acl2::ts-masses (s03-signed-score-words words)
                                        (acl2::ts-maximum (s03-signed-score-words words))
                                        acl2::*s03-source-sampling-image*))))
                 (:instance stories260k-fit03-source-crossing-clocks-select-the-first-mass-interval
                            (masses (acl2::ts-masses (s03-signed-score-words words)
                                      (acl2::ts-maximum (s03-signed-score-words words))
                                      acl2::*s03-source-sampling-image*))
                            (target (acl2::ts-target (acl2::ts-draw (list lo hi))
                                       (acl2::ts-total (acl2::ts-masses (s03-signed-score-words words)
                                          (acl2::ts-maximum (s03-signed-score-words words))
                                          acl2::*s03-source-sampling-image*))))))
           :in-theory (e/d (s03-sampler-result-of-extracted-stages acl2::ts-sample)
                           (s03-sampler-ordered-mass-scan s03-sampler-draw-from-two-source-clocks
                            s03-sampler-product-run s03-sampler-cross-rows s03-signed-score-words
                            acl2::ts-draw acl2::ts-target acl2::ts-select acl2::ts-maximum
                            acl2::ts-masses acl2::ts-total acl2::ts-advance))))
  :rule-classes nil)
