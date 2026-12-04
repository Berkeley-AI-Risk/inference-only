(in-package "SV")
(include-book "native-fast-writeback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-product-writeback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-writeback-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-original-arithmetic-site-list (n)
  (if (zp n) nil
    (cons (1- n) (s14-original-arithmetic-site-list (1- n)))))

(defthmd s14-native-writeback-proofs-partition-all-104-original-sites
  (let* ((all (s14-original-arithmetic-site-list 104))
         (covered (append *s14-fast-certified-sites* *s14-native-product-clock-sites*
                          *s14-root-sites* *s14-div-sites*)))
    (and (equal (len *s14-fast-certified-sites*) 50)
         (equal (len *s14-native-product-clock-sites*) 34)
         (equal (len *s14-root-sites*) 3)
         (equal (len *s14-div-sites*) 17)
         (no-duplicatesp-equal covered)
         (subsetp-equal all covered)
         (subsetp-equal covered all))))
