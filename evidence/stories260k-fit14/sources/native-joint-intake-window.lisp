; The age-two intake uses the two literal samples retained by the service slot.
(in-package "SV")

(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-fetch-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm s14-two-recorded-samples-form-the-exact-proper-list
   (implies (and (true-listp samples) (equal (len samples) 2))
     (equal samples (list (car samples) (cadr samples))))
   :rule-classes nil
   :hints (("Goal"
     :expand ((len samples) (len (cdr samples)) (len (cddr samples)))
     :do-not-induct t))))

(local
 (defthmd s14-no-intake-window-samples-hold-the-current-state
   (equal (s14-native-arithmetic-history prior nil) prior)
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-arithmetic-history (:e endp))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-two-intake-window-samples-reach-the-actual-issue-state
   (equal (s14-native-arithmetic-history entry (list r0 r1))
          (s14-intake-age-two-state entry r0 r1))
   :hints (("Goal"
     :expand ((s14-native-arithmetic-history entry (list r0 r1))
              (s14-native-arithmetic-history (s14-public-native-high entry 1 r0) (list r1)))
     :in-theory (union-theories '(s14-intake-age-two-state s14-no-intake-window-samples-hold-the-current-state
                  (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-reached-age-two-slot-history-uses-the-actual-intake-state-and-pin-samples
  (b* (((list entry & samples) witness) (r0 (car samples)) (r1 (cadr samples)))
    (implies (and (acl2::tp-get :plan ref) (equal (acl2::tp-get :age ref) 2)
                  (s14-fitted-slot-history-p witness prior ref)
                  (s14-reached-arithmetic-interval-p prior (list rx)))
      (and (equal (s14-intake-age-two-state entry r0 r1) prior)
           (equal samples (list r0 r1))
           (s14-reached-arithmetic-interval-p entry (list r0 r1 rx)))))
  :hints (("Goal"
    :use ((:instance s14-two-recorded-samples-form-the-exact-proper-list
            (samples (caddr witness)))
          (:instance s14-two-intake-window-samples-reach-the-actual-issue-state
            (entry (car witness)) (r0 (car (caddr witness))) (r1 (cadr (caddr witness))))
          (:instance s14-reached-arithmetic-interval-splits-at-any-prefix
            (prior (car witness)) (prefix (caddr witness)) (suffix (list rx))))
    :in-theory (union-theories '(s14-fitted-slot-history-p acl2::append-of-cons
          acl2::append-when-not-consp (:e posp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-age-two-slot-supplies-the-qualified-intake-prefix
  (b* (((list entry & samples) witness)
       (r0 (car samples)) (r1 (cadr samples))
       (view (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (acl2::tp-get :plan ref) (equal (acl2::tp-get :age ref) 2)
                  (s14-fitted-slot-history-p witness prior ref)
                  (s14-reached-arithmetic-interval-p prior (list rx))
                  (equal (m5d-vg-cursor-view entry) view)
                  (s14-progress-domain view)
                  (< 2 (acl2::m5d-pc-slot pc ell pos))
                  (m5d-vg-healthy-contacts entry r0)
                  (m5d-vg-healthy-contacts (s14-public-native-high entry 1 r0) r1))
      (s14-intake-prefix-p entry r0 r1 rx pc i j k ell pos limit)))
  :hints (("Goal"
    :use (s14-reached-age-two-slot-history-uses-the-actual-intake-state-and-pin-samples)
    :in-theory (union-theories '(s14-intake-prefix-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
