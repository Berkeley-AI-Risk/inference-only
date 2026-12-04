(in-package "SV")
(include-book "immutable-addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Build successive ranges to discharge each of the 104 concrete FGL obligations once.
(defun s14-nested-address-claims (n)
 (if (zp n) nil
  (let ((claim (acl2::packn-pos (list 's14-rom-claims-below- n) 's14-native-rom-addresses))
        (specific (acl2::packn-pos (list 's14-fitted-rom-address-pc- (1- n)) 's14-native-rom-addresses))
        (previous (acl2::packn-pos (list 's14-rom-claims-below- (1- n)) 's14-native-rom-addresses)))
    (cons `(local (defthm ,claim
              (implies (and (natp pc) (< pc ,n) (s14-in-address-domain pc i j k ell pos token arg0))
                       (s14-native-rom-address-refines pc i j k ell pos token))
              :hints (("Goal" :cases ((equal pc ,(1- n))) :use ,(if (equal n 1) (list specific) (list specific previous))
                      :in-theory (e/d (natp) (s14-in-address-domain s14-native-rom-address-refines))))
              :rule-classes nil))
       (s14-nested-address-claims (1- n))))))
(make-event (cons 'progn (reverse (s14-nested-address-claims 104))))
(defthm s14-every-native-model-address-refines-m1
 (implies (and (natp pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token arg0))
          (s14-native-rom-address-refines pc i j k ell pos token))
 :hints (("Goal" :use s14-rom-claims-below-104 :in-theory (theory 'minimal-theory)))
 :rule-classes nil)
