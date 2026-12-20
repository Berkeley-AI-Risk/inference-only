(in-package "ACL2")

(include-book "final-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-upward-fit-stays-in-the-exponent-search-range
   (let ((end (ssv-exponent-up values exps start)))
     (implies (<= -32 start)
              (and (integerp end) (<= -32 end) (<= end 32))))
   :hints (("Goal"
            :induct (ssv-exponent-up values exps start)
            :in-theory (e/d (ssv-exponent-up) (ssv-fits))))))

(local
 (defthm fq468-final-rms-downward-fit-stays-in-the-exponent-search-range
   (let ((end (ssv-exponent-down values exps start)))
     (implies (and (<= -32 start) (<= start 32))
              (and (integerp end) (<= -32 end) (<= end 32))))
   :hints (("Goal"
            :induct (ssv-exponent-down values exps start)
            :in-theory (e/d (ssv-exponent-down) (ssv-fits))))))

(defthm fq468-final-rms-model-exponent-fits-the-signed-head-input
  (let ((exponent (car (fq468-final-rms-reference frame image))))
    (and (signed-byte-p 8 exponent)
         (<= -32 exponent) (<= exponent 32)))
  :hints (("Goal"
           :in-theory (e/d (fq468-final-rms-reference ssv-normalize ssv-normalize-mixed
                            ssv-select-exponent signed-byte-p integer-range-p)
                           (fq468-final-rms-source-exponent fq468-final-rms-raw-values
                            ssv-exponent-up ssv-exponent-down ssv-candidate ssv-mantissas ssv-repeat)))))
