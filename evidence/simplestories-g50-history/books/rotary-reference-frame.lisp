(in-package "SV")

(include-book "rotary-lane-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-table-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-row-markers" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-rotary-lane-signed-payload (payload)
  (list (logext 16 (first payload)) (logext 16 (second payload))
        (logext 16 (third payload)) (logext 16 (fourth payload)) (logext 8 (fifth payload))))

(defund fq468-rotary-lane-native-accumulators (payload)
  (let ((signed (fq468-rotary-lane-signed-payload payload)))
    (list (fq468-rotary-accumulator0 (first signed) (second signed) (third signed) (fourth signed))
          (fq468-rotary-accumulator1 (first signed) (second signed) (third signed) (fourth signed)))))

(defund fq468-rotary-authenticated-normalized-payload (normalized row position half image)
  (list (loghead 16 (nth row (cdr normalized)))
        (loghead 16 (nth (+ 32 row) (cdr normalized)))
        (loghead 16 (fq468-rotary-table-coefficient 0 position half image))
        (loghead 16 (fq468-rotary-table-coefficient 1 position half image))
        (loghead 8 (car normalized))))

(defund fq468-rotary-decode-captured-record (row bits last)
  (list row (logext 50 bits) (logext 8 (logtail 50 bits)) last))

(defund fq468-rotary-payload-model-record (upper stage head half payload)
  (let* ((accums (fq468-rotary-lane-native-accumulators payload))
         (acc (if upper (second accums) (first accums)))
         (row (+ (* 64 head) half (if upper 32 0))))
    (fq468-rotary-decode-captured-record
     row (logapp 50 (loghead 50 (fq468-rotary-raw acc)) (fifth payload))
     (if (and upper (equal half 31) (equal head (1- (fq468-rotary-stage-heads stage)))) 1 0))))

(defun fq468-rotary-model-head-half-records (n upper stage head half normalized position image)
  (if (zp n)
      nil
    (let* ((row (+ (* 64 head) half))
           (payload (fq468-rotary-authenticated-normalized-payload normalized row position half image)))
      (cons (fq468-rotary-payload-model-record upper stage head half payload)
            (fq468-rotary-model-head-half-records (1- n) upper stage head (+ 1 half) normalized position image)))))

(defund fq468-rotary-model-head-records (stage head normalized position image)
  (append (fq468-rotary-model-head-half-records 32 nil stage head 0 normalized position image)
          (fq468-rotary-model-head-half-records 32 t stage head 0 normalized position image)))

(defun fq468-rotary-model-frame-records (n stage head normalized position image)
  (if (zp n)
      nil
    (append (fq468-rotary-model-head-records stage head normalized position image)
            (fq468-rotary-model-frame-records (1- n) stage (+ 1 head) normalized position image))))

(local
 (defthm fq468-rotary-reference-half-has-the-indexed-record-count
   (equal (len (fq468-rotary-model-head-half-records n upper stage head half normalized position image))
          (nfix n))
   :hints (("Goal"
            :induct (fq468-rotary-model-head-half-records n upper stage head half normalized position image)
            :in-theory (disable (tau-system) fq468-rotary-payload-model-record
                                fq468-rotary-authenticated-normalized-payload)))))

(defthm fq468-rotary-reference-frame-has-sixty-four-records-per-head
  (equal (len (fq468-rotary-model-frame-records n stage head normalized position image))
         (* 64 (nfix n)))
  :hints (("Goal"
           :induct (fq468-rotary-model-frame-records n stage head normalized position image)
           :in-theory (e/d (fq468-rotary-model-head-records)
                           ((tau-system) fq468-rotary-model-head-half-records))))
  :rule-classes nil)
