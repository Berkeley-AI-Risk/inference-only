; The scalar proof uses the same four physical and original endpoint fields.
(in-package "SV")

(include-book "native-joint-v2-prefix-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-scalar-and-scratch-prefixes-share-the-first-four-fields
   (b* ((scratch (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
     (equal (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks)
            (list (car scratch) (cadr scratch) (caddr scratch) (cadddr scratch))))
   :hints (("Goal"
     :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
     :in-theory (union-theories '(s14-joint-defined-scratch-prefix s14-fitted-scalar-service-prefix
           endp (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-v2-common-prefix-is-the-literal-scalar-endpoint
  (b* (((list prior & & phase ref marks & & & & past) prefix)
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (rom (acl2::stories260k-fixed-rom)))
    (implies (s14-v2-prefix-storage-origin-p bank powerup prefix)
      (equal (s14-fitted-scalar-service-prefix past 1 rom initial nil (acl2::tp-reset) nil)
             (list prior phase ref marks))))
  :hints (("Goal"
    :use ((:instance s14-scalar-and-scratch-prefixes-share-the-first-four-fields
             (history (caddr (cddddr (cddddr prefix)))) (edge 1)
             (rom (acl2::stories260k-fixed-rom)) (phase nil) (ref (acl2::tp-reset))
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1)) (marks nil) (defined nil)))
    :in-theory (union-theories '(s14-v2-prefix-storage-origin-p s14-fetch-storage-prefix
          (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
