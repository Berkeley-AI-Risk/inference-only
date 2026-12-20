(in-package "SV")

(include-book "projection-normalizer-captured-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund fq468-projection-model-labels-in-order (records base total)
  (if (endp records)
      t
    (and (equal (caar records) base)
         (equal (fourth (car records)) (if (equal base (1- total)) 1 0))
         (fq468-projection-model-labels-in-order (cdr records) (+ 1 base) total))))

(local (defthm fq468-projection-model-labels-in-order-append
  (implies (integerp base)
           (equal (fq468-projection-model-labels-in-order (append a b) base total)
                  (and (fq468-projection-model-labels-in-order a base total)
                       (fq468-projection-model-labels-in-order b (+ base (len a)) total))))
  :hints (("Goal" :induct (fq468-projection-model-labels-in-order a base total)
           :in-theory (enable fq468-projection-model-labels-in-order)))))

(local (defthm fq468-projection-model-record-generation-distributes-over-append
  (equal (fq468-projection-model-row-records (append a b) xs stripes meta input-exp)
         (append (fq468-projection-model-row-records a xs stripes meta input-exp)
                 (fq468-projection-model-row-records b xs stripes meta input-exp)))
  :hints (("Goal" :induct (append a b)
           :in-theory (disable fq468-projection-model-row-record)))))

(local (defthm fq468-projection-model-label-generation-distributes-over-append
  (equal (fq468-projection-label-job-rows (append a b) base total)
         (append (fq468-projection-label-job-rows a base total)
                 (fq468-projection-label-job-rows b base total)))
  :hints (("Goal" :induct (append a b)
           :in-theory (disable fq468-projection-label-job-row)))))

(local (defthm fq468-projection-labeled-model-prefix-has-its-rows-and-terminal
  (let ((records (fq468-projection-label-job-rows
                  (fq468-projection-model-row-records (fq468-projection-emit-row-prefix count)
                                                     xs stripes meta input-exp)
                  base total)))
    (implies (and (natp count) (integerp base))
             (and (equal (len records) count)
                  (fq468-projection-model-labels-in-order records base total))))
  :hints (("Goal" :induct (fq468-projection-emit-row-prefix count)
           :in-theory (e/d (fq468-projection-model-labels-in-order
                            fq468-projection-label-job-row fq468-projection-model-row-record)
                           (acl2::ssv-group-values acl2::ssv-group-exponents nth))
           :do-not '(generalize eliminate-destructors)))))

(local (defun fq468-qkv-slot-label-induction (schedule group base)
  (if (endp schedule)
      (list group base)
    (fq468-qkv-slot-label-induction (cdr schedule) (+ 1 group) (+ 64 base)))))

(defthm fq468-qkv-model-frame-has-exactly-its-contiguous-slots
  (let* ((groups (fq468-qkv-native-frame-groups schedule layer job group image))
         (records (fq468-projection-frame-model-rows groups base total xs input-exp)))
    (implies (integerp base)
             (and (equal (len records) (* 64 (len schedule)))
                  (fq468-projection-model-labels-in-order records base total))))
  :hints (("Goal"
           :induct (fq468-qkv-slot-label-induction schedule group base)
           :in-theory (e/d (fq468-projection-frame-model-group fq468-projection-model-labels-in-order)
                           (acl2::ssv-stripes acl2::ssv-region
                            fq468-fixed-projection-weight-base fq468-fixed-projection-meta-base
                            fq468-projection-emit-row-prefix fq468-projection-model-row-records
                            fq468-projection-label-job-rows
                            (:executable-counterpart fq468-projection-emit-row-prefix)))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-projection-packed-input-record-is-a-58-bit-word
  (unsigned-byte-p 58 (fq468-projection-packed-input-record record))
  :hints (("Goal" :in-theory (e/d (fq468-projection-packed-input-record
                                    bitops::unsigned-byte-p-of-logapp)
                                   (logapp loghead unsigned-byte-p))))))

(local (defthm fq468-projection-latest-input-word-if-present-fits-in-ram
  (implies (fq468-projection-latest-input-word records slot)
           (unsigned-byte-p 58 (fq468-projection-latest-input-word records slot)))
  :hints (("Goal" :induct (fq468-projection-latest-input-word records slot)
           :in-theory (disable fq468-projection-packed-input-record unsigned-byte-p)))))

(local (defthm fq468-projection-contiguous-model-rows-supply-every-slot
  (implies (and (integerp base) (integerp slot) (<= base slot) (< slot (+ base (len records)))
                (fq468-projection-model-labels-in-order records base total))
           (unsigned-byte-p 58 (fq468-projection-latest-input-word records slot)))
  :hints (("Goal" :induct (fq468-projection-model-labels-in-order records base total)
           :in-theory (e/d (fq468-projection-model-labels-in-order)
                           (fq468-projection-packed-input-record unsigned-byte-p))
           :do-not '(generalize eliminate-destructors)))))

(defthm fq468-qkv-every-fixed-model-slot-has-a-packed-input-word
  (let* ((total (if (equal job 0) 256 128))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp)))
    (implies (and (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (natp slot) (< slot total))
             (unsigned-byte-p 58 (fq468-projection-latest-input-word records slot))))
  :hints (("Goal"
           :use ((:instance fq468-qkv-model-frame-has-exactly-its-contiguous-slots
                    (group 0) (base 0) (total (if (equal job 0) 256 128)))
                 (:instance fq468-projection-contiguous-model-rows-supply-every-slot
                    (base 0) (total (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))))
           :in-theory (e/d (fq468-fixed-projection-groups)
                           (fq468-qkv-native-frame-groups fq468-projection-frame-model-rows
                            fq468-projection-model-labels-in-order fq468-projection-latest-input-word
                            fq468-projection-contiguous-model-rows-supply-every-slot
                            unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
