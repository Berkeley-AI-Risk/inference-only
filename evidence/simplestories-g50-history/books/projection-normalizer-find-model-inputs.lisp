(in-package "SV")

(include-book "projection-normalizer-select-lower-bound" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-source-bounds" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "nrm-arith" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-projection-model-scalar-rows (count slot records)
  (if (zp count)
      nil
    (let ((word (fq468-projection-latest-input-word records slot)))
      (cons (cons (acl2::nrm-record-raw word) (acl2::nrm-record-exponent word))
            (fq468-projection-model-scalar-rows (1- count) (+ 1 slot) records)))))

(local (defthm fq468-projection-decoded-scalar-row-fits-the-model-types
  (and (signed-byte-p 50 (acl2::nrm-record-raw word))
       (signed-byte-p 8 (acl2::nrm-record-exponent word)))
  :hints (("Goal" :in-theory (enable acl2::nrm-record-raw acl2::nrm-record-exponent)))))

(defthm fq468-projection-model-scalar-rows-have-the-frame-length-and-types
  (let ((rows (fq468-projection-model-scalar-rows count slot records)))
    (and (equal (len (strip-cars rows)) (nfix count))
         (equal (len (strip-cdrs rows)) (nfix count))
         (acl2::nrm-rows-p (strip-cars rows) (strip-cdrs rows))))
  :hints (("Goal"
           :induct (fq468-projection-model-scalar-rows count slot records)
           :in-theory (e/d (acl2::nrm-rows-p strip-cars strip-cdrs)
                           (signed-byte-p fq468-projection-latest-input-word
                            acl2::nrm-record-raw acl2::nrm-record-exponent))))
  :rule-classes nil)

(local (defun fq468-projection-model-scalar-index-induction (i count slot)
  (if (or (zp i) (zp count))
      (list i count slot)
    (fq468-projection-model-scalar-index-induction (1- i) (1- count) (+ 1 slot)))))

(defthm fq468-projection-model-scalar-row-decodes-its-indexed-word
  (let ((rows (fq468-projection-model-scalar-rows count slot records))
        (word (fq468-projection-latest-input-word records (+ slot i))))
    (implies (and (natp i) (natp slot) (natp count) (< i count))
             (and (equal (nth i (strip-cars rows)) (acl2::nrm-record-raw word))
                  (equal (nth i (strip-cdrs rows)) (acl2::nrm-record-exponent word)))))
  :hints (("Goal"
           :induct (fq468-projection-model-scalar-index-induction i count slot)
           :in-theory (e/d (nth strip-cars strip-cdrs)
                           (fq468-projection-latest-input-word acl2::nrm-record-raw
                            acl2::nrm-record-exponent))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((fq468-projection-model-scalar-rows count slot records))
           :do-not-induct t))
  :rule-classes nil)

; A pass can detect an out-of-range rounded i16 value. Bound the actual
; shifter count and its intermediate result even when a row does not fit i16.
(defun fq468-projection-find-words-in-shift-domain (count records candidate)
  (if (zp count)
      t
    (let* ((word (fq468-projection-latest-input-word records (1- count)))
           (exponent (acl2::nrm-record-exponent word)))
      (and (<= exponent 31)
           (<= -62 (- candidate exponent))
           (<= (fq468-projection-record-fit-exponent word) candidate)
           (fq468-projection-find-words-in-shift-domain (1- count) records candidate)))))

(defthm fq468-projection-find-domain-covers-each-model-slot
  (let ((word (fq468-projection-latest-input-word records slot)))
    (implies (and (natp slot) (natp count) (< slot count)
                  (fq468-projection-find-words-in-shift-domain count records candidate))
             (and (<= (acl2::nrm-record-exponent word) 31)
                  (<= -62 (- candidate (acl2::nrm-record-exponent word)))
                  (<= (fq468-projection-record-fit-exponent word) candidate))))
  :hints (("Goal"
           :induct (fq468-projection-find-words-in-shift-domain count records candidate)
           :in-theory (disable fq468-projection-latest-input-word acl2::nrm-record-exponent
                               fq468-projection-record-fit-exponent)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local
 (defthm fq468-qkv-model-row-stays-in-shift-domain-at-or-above-select
   (let* ((total (if (equal job 0) 256 128))
          (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
          (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
          (initial (fourth (fq468-projection-select-model-state total total records)))
          (word (fq468-projection-latest-input-word records slot))
          (exponent (acl2::nrm-record-exponent word)))
     (implies (and (natp slot) (< slot total)
                   (natp layer) (< layer 6) (member-equal job '(0 1 2))
                   (equal (len schedule) (fq468-fixed-projection-groups job))
                   (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                   (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                   (integerp candidate) (<= initial candidate) (<= candidate 31))
              (and (<= exponent 31)
                   (<= -62 (- candidate exponent))
                   (<= (fq468-projection-record-fit-exponent word) candidate))))
   :hints (("Goal"
            :use (fq468-qkv-each-fixed-model-word-has-a-bounded-source-exponent
                  (:instance fq468-projection-select-candidate-bounds-the-first-fit-of-every-visited-record
                    (slots (if (equal job 0) 256 128)) (rows (if (equal job 0) 256 128))
                    (watched slot)
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))))
            :in-theory (e/d (fq468-projection-source-exponent-p)
                            ((tau-system) fq468-projection-select-model-state
                             fq468-projection-latest-input-word acl2::nrm-record-exponent
                             fq468-projection-record-fit-exponent
                             fq468-qkv-native-frame-groups fq468-projection-frame-model-rows
                             qpw-wordsp fq468-projection-image-metadata-agrees))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-projection-shift-domain-count-induct (count)
   (if (zp count)
       nil
     (cons count (fq468-projection-shift-domain-count-induct (1- count))))))

(defthm fq468-qkv-model-frame-stays-in-shift-domain-at-or-above-select
  (let* ((total (if (equal job 0) 256 128))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (initial (fourth (fq468-projection-select-model-state total total records))))
    (implies (and (natp count) (<= count total)
                  (natp layer) (< layer 6) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (qpw-wordsp image) (fq468-projection-image-metadata-agrees image)
                  (integerp input-exp) (<= -32 input-exp) (<= input-exp 32)
                  (integerp candidate) (<= initial candidate) (<= candidate 31))
             (fq468-projection-find-words-in-shift-domain count records candidate)))
  :hints (("Goal"
           :induct (fq468-projection-shift-domain-count-induct count)
           :in-theory (e/d (fq468-projection-find-words-in-shift-domain)
                           ((tau-system) fq468-projection-select-model-state
                            fq468-projection-latest-input-word acl2::nrm-record-exponent
                            fq468-projection-record-fit-exponent fq468-qkv-native-frame-groups
                            fq468-projection-frame-model-rows qpw-wordsp
                            fq468-projection-image-metadata-agrees))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-qkv-model-row-stays-in-shift-domain-at-or-above-select
                    (slot (1- count))))
           :do-not-induct t))
  :rule-classes nil)
