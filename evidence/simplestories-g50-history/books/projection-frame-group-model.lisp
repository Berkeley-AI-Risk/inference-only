(in-package "SV")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun fq468-down-weight-stripes (n column packed)
  (if (zp n)
      nil
    (cons (acl2::ssv-stripe packed column)
          (fq468-down-weight-stripes (1- n) (1+ (nfix column)) packed))))

(defun fq468-qkv-native-frame-groups (schedule layer job group image)
  (if (endp schedule)
      nil
    (let ((clocks (car schedule)))
      (cons (list (first clocks) (second clocks) 64
                  (acl2::ssv-stripes image (fq468-fixed-projection-weight-base layer job group))
                  (acl2::ssv-region image (fq468-fixed-projection-meta-base layer job group) 8))
            (fq468-qkv-native-frame-groups (cdr schedule) layer job (+ 1 group) image)))))

(defun fq468-gate-up-native-frame-groups (schedule layer job group image)
  (if (endp schedule)
      nil
    (let ((segment (car schedule)))
      (cons (list (first segment) (second segment) (fq468-fixed-projection-lanes job group)
                  (acl2::ssv-stripes image (fq468-fixed-projection-weight-base layer job group))
                  (acl2::ssv-region image (fq468-fixed-projection-meta-base layer job group) 8))
            (fq468-gate-up-native-frame-groups (cdr schedule) layer job (1+ group) image)))))

(defun fq468-down-native-frame-groups (schedule layer group image)
  (if (endp schedule)
      nil
    (let* ((segment (car schedule))
           (base (fq468-fixed-projection-weight-base layer 6 group))
           (stripes (fq468-down-weight-stripes 682 0 (acl2::ssv-region image base 1705)))
           (meta (acl2::ssv-region image (fq468-fixed-projection-meta-base layer 6 group) 8)))
      (cons (list (first segment) (second segment) 64 stripes meta)
            (fq468-down-native-frame-groups (cdr schedule) layer (+ 1 group) image)))))
