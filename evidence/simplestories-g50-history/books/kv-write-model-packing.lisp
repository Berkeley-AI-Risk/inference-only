(in-package "SV")

(include-book "kv-write-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-data-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-kv-write-model-pairs (count lane address keys values)
  (if (zp count)
      nil
    (let ((coordinate (logapp 4 lane address)))
      (cons (fq468-kv-stage-packed-pair (nth coordinate keys) (nth coordinate values))
            (fq468-kv-write-model-pairs (1- count) (+ 1 lane) address keys values)))))

(local (defthm fq468-kv-write-stage-pair-selects-model-key
  (equal (logapp 16 (fq468-kv-stage-packed-pair key value) rest)
         (logapp 16 key rest))
  :hints (("Goal"
           :use ((:instance bitops::logapp-of-loghead
                   (n 16) (m 16) (x (fq468-kv-stage-packed-pair key value)) (y rest))
                 (:instance bitops::logapp-of-loghead (n 16) (m 16) (x key) (y rest)))
           :in-theory (e/d (fq468-kv-stage-packed-pair bitops::loghead-of-logapp-1)
                           (bitops::logapp-of-loghead logapp loghead))
           :do-not-induct t))))

(local (defthm fq468-kv-write-stage-pair-selects-model-value
  (equal (logapp 16 (logtail 16 (fq468-kv-stage-packed-pair key value)) rest)
         (logapp 16 value rest))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-stage-packed-pair bitops::logtail-of-logapp-2 bitops::logapp-of-loghead)
                           (loghead logtail logapp))
           :do-not-induct t))))

(defthm fq468-kv-write-packing-model-pairs-produces-the-reference-lanes
  (equal
   (fq468-kv-write-pack-selected-pairs (fq468-kv-write-model-pairs count lane address keys values) value-p)
   (fq468-kv-write-reference-lanes count lane address (if value-p values keys)))
  :hints (("Goal"
           :induct (fq468-kv-write-model-pairs count lane address keys values)
           :in-theory (disable fq468-kv-stage-packed-pair logapp logtail nth)))
  :rule-classes nil)
