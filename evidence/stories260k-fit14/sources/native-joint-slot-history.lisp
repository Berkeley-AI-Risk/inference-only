; Record the fitted entry state and actual RX samples of the current slot.
(in-package "SV")

(include-book "native-joint-slot-source-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund s14-fitted-slot-history-p (witness prior ref)
  (implies (and (acl2::tp-get :plan ref) (posp (acl2::tp-get :age ref)))
    (b* (((list entry entry-ref samples) witness))
      (and (equal (nfix (acl2::tp-get :age entry-ref)) 0)
           (equal (acl2::tp-get :plan entry-ref) (acl2::tp-get :plan ref))
           (equal (acl2::tp-get :index entry-ref) (acl2::tp-get :index ref))
           (equal (acl2::tp-get :ram entry-ref) (acl2::tp-get :ram ref))
           (equal (acl2::tp-get :tape entry-ref) (acl2::tp-get :tape ref))
           (true-listp samples)
           (equal (len samples) (acl2::tp-get :age ref))
           (equal prior (s14-native-arithmetic-history entry samples))
           (s14-reached-arithmetic-interval-p entry samples)))))

(defund s14-fitted-slot-history-next (pins prior ref witness)
  (let ((rx (cadr pins)))
    (and (equal (acl2::m5ds-phase pins ref) :run)
         (if (zp (acl2::tp-get :age ref))
             (list prior ref (list rx))
           (list (car witness) (cadr witness)
                 (append (caddr witness) (list rx)))))))

(local
 (defthmd s14-fitted-slot-arithmetic-history-of-no-samples
   (equal (s14-native-arithmetic-history prior nil) prior)
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-arithmetic-history (:e endp))
        (theory 'minimal-theory))))))

(defthmd s14-fitted-slot-arithmetic-history-appends
  (equal (s14-native-arithmetic-history entry (append a b))
         (s14-native-arithmetic-history (s14-native-arithmetic-history entry a) b))
  :hints (("Goal"
    :induct (s14-native-arithmetic-history entry a)
    :in-theory (union-theories '(s14-native-arithmetic-history binary-append
          endp car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-literal-service-clock-extends-the-actual-fitted-slot-history
  (let ((next (s14-public-native-high prior (car pins) (cadr pins)))
        (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-fitted-slot-history-p witness prior ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref))
      (s14-fitted-slot-history-p (s14-fitted-slot-history-next pins prior ref witness)
                                 next next-ref)))
  :hints (("Goal"
    :cases ((zp (acl2::tp-get :age ref)))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          s14-original-running-service-clock-qualifies-the-real-arithmetic-interval
          (:instance s14-fitted-slot-arithmetic-history-appends
            (entry (car witness)) (a (caddr witness)) (b (list (cadr pins))))
          (:instance s14-reached-arithmetic-interval-splits-at-any-prefix
            (prior (car witness)) (prefix (caddr witness)) (suffix (list (cadr pins)))))
    :in-theory (union-theories '(s14-fitted-slot-history-p s14-fitted-slot-history-next
          s14-fitted-slot-arithmetic-history-of-no-samples
          acl2::true-listp-of-append acl2::len-of-append
          zp posp nfix acl2::nfix-when-natp true-listp len binary-append
          (:e endp) (:e zp) (:e posp) (:e equal) (:e binary-+) (:e <)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :expand ((s14-native-arithmetic-history prior (list (cadr pins)))
             (s14-native-arithmetic-history (s14-native-arithmetic-history
                (car witness) (caddr witness)) (list (cadr pins))))
    :do-not '(preprocess) :do-not-induct t)))
