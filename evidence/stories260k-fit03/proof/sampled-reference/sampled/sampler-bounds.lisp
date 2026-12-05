(in-package "ACL2")
(include-book "sampler" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(defun ts-q30-masses-p (masses)
  (if (endp masses) t
    (and (natp (car masses)) (<= (car masses) #x40000000)
         (ts-q30-masses-p (cdr masses)))))

(local (defthm ts-table-index-retains-q30-bound
  (implies (ts-q30-masses-p table)
           (<= (nfix (nth index table)) #x40000000))
  :hints (("Goal" :induct (nth index table)))
  :rule-classes :linear))

(local (defthm ts-one-mass-has-q30-bound
  (implies (ts-q30-masses-p table)
           (<= (ts-mass best score table) #x40000000))
  :hints (("Goal" :use ((:instance ts-table-index-retains-q30-bound
                                   (index (ash (nfix (- (ifix best) (ifix score))) -8))))
           :in-theory (disable ash nth nfix ifix)))
  :rule-classes :linear))

(defthmd ts-mass-table-produces-q30-masses
  (implies (ts-q30-masses-p table)
           (ts-q30-masses-p (ts-masses scores best table)))
  :hints (("Goal" :induct (ts-masses scores best table)
           :in-theory (disable ts-mass))))

(defthmd ts-mass-count-is-score-count
  (equal (len (ts-masses scores best table)) (len scores))
  :hints (("Goal" :induct (ts-masses scores best table) :in-theory (disable ts-mass))))

(defthmd ts-mass-total-is-bounded-by-count
  (implies (ts-q30-masses-p masses)
           (<= (ts-total masses) (* #x40000000 (len masses))))
  :hints (("Goal" :induct (ts-total masses))))

(defthmd ts-512-score-masses-fit-the-fitted-sum
  (implies (and (ts-q30-masses-p table) (<= (len scores) 512))
           (and (natp (ts-total (ts-masses scores best table)))
                (<= (ts-total (ts-masses scores best table)) #x8000000000)
                (unsigned-byte-p 40 (ts-total (ts-masses scores best table)))))
  :hints (("Goal" :use (ts-mass-table-produces-q30-masses ts-mass-count-is-score-count
                        (:instance ts-mass-total-is-bounded-by-count (masses (ts-masses scores best table))))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (ts-masses ts-mass ts-total)))))

(defthmd ts-signed-score-difference-fits-the-fitted-word
  (implies (and (signed-byte-p 40 best) (signed-byte-p 40 score) (<= score best))
           (unsigned-byte-p 40 (- best score)))
  :hints (("Goal" :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p))))

(local (defthm ts-maximum-is-a-score
  (implies (and (consp scores) (integer-listp scores))
           (member-equal (ts-maximum scores) scores))
  :hints (("Goal" :induct (ts-maximum scores)))))

(local (defthm ts-total-includes-the-full-mass-of-a-maximal-score
  (implies (and (integerp best) (member-equal best scores)
                (equal (car table) #x40000000))
           (<= #x40000000 (ts-total (ts-masses scores best table))))
  :hints (("Goal" :induct (ts-masses scores best table)
           :in-theory (disable ash nth)))
  :rule-classes :linear))

(defthmd ts-nonempty-integer-scores-have-positive-sampling-mass
  (implies (and (consp scores) (integer-listp scores) (equal (car table) #x40000000))
           (<= #x40000000 (ts-total (ts-masses scores (ts-maximum scores) table))))
  :hints (("Goal" :use ((:instance ts-total-includes-the-full-mass-of-a-maximal-score
                                  (best (ts-maximum scores))))
           :in-theory (disable ts-maximum ts-masses ts-mass ts-total))))

(local (defthm ts-u64-fits
  (unsigned-byte-p 64 (ts-u64 word))
  :hints (("Goal" :in-theory (e/d (ts-u64) (loghead unsigned-byte-p))))))

(local (defthm ts-target-is-natural
  (natp (ts-target word total))
  :hints (("Goal" :use (ts-u64-fits
                        (:instance <=-of-0-and-floor-when-both-nonnegative
                                   (i (* (ts-u64 word) (nfix total))) (j (expt 2 64))))
           :nonlinearp t
           :in-theory (e/d (ts-target ash floor-normalize-denominator unsigned-byte-p integer-range-p)
                           (ts-u64 floor floor-of-*-of-/-and-1 ts-u64-fits
                                   <=-of-0-and-floor-when-both-nonnegative))))
  :rule-classes :type-prescription))

(defthmd ts-sampling-target-is-inside-total-mass
  (implies (posp total)
           (and (natp (ts-target word total))
                (< (ts-target word total) total)))
  :hints (("Goal" :use (ts-u64-fits
                        (:instance <-of-floor-arg1
                                   (i (* (ts-u64 word) total)) (j (expt 2 64)) (k total)))
           :nonlinearp t
           :in-theory (e/d (ts-target ash floor-normalize-denominator unsigned-byte-p integer-range-p)
                           (ts-u64 floor floor-of-*-of-/-and-1 ts-u64-fits <-of-floor-arg1)))))

(defthmd ts-mass-prefix-cannot-exceed-the-total
  (<= (ts-total (take count masses)) (ts-total masses))
  :hints (("Goal" :induct (take count masses)
           :in-theory (enable take))))

(defthmd ts-512-scores-yield-a-valid-sampled-token
  (implies (and (equal (len scores) 512) (integer-listp scores)
                (equal (car table) #x40000000))
           (unsigned-byte-p 9 (car (ts-sample scores table rng))))
  :hints (("Goal"
           :use ((:instance ts-nonempty-integer-scores-have-positive-sampling-mass)
                 (:instance ts-mass-count-is-score-count (best (ts-maximum scores)))
                 (:instance ts-sampling-target-is-inside-total-mass
                            (word (ts-draw rng)) (total (ts-total (ts-masses scores (ts-maximum scores) table))))
                 (:instance ts-positive-interval-selects-a-row
                            (masses (ts-masses scores (ts-maximum scores) table))
                            (target (ts-target (ts-draw rng)
                                               (ts-total (ts-masses scores (ts-maximum scores) table))))))
           :in-theory (e/d (ts-sample unsigned-byte-p integer-range-p)
                           (ts-select ts-maximum ts-masses ts-draw ts-total ts-target)))))
