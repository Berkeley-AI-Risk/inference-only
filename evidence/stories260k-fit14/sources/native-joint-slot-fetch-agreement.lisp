; The ISSUE proof and the retirement proof use identical literal FETCH samples.
(in-package "SV")

(include-book "native-joint-fetch-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-fetch-witness-nth-uses-the-literal-field
   (and (equal (nth 0 fetch) (car fetch))
        (equal (nth 1 fetch) (cadr fetch))
        (equal (nth 4 fetch) (car (cddddr fetch))))
   :hints (("Goal" :in-theory (enable nth)))))

(defund s14-slot-and-fetch-samples-agree-p (slot fetch ref)
  (implies (acl2::tp-get :plan ref)
    (case (acl2::tp-get :age ref)
      (1 (equal slot (list (car fetch) (cadr fetch) (list (car (cddddr fetch))))))
      (2 (equal slot (list (car fetch) (cadr fetch)
                           (list (car (cddddr fetch)) (cadr (cddddr fetch))))))
      (otherwise t))))

(defthmd s14-one-service-clock-keeps-the-two-slot-and-observer-samples-identical
  (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                (s14-actual-two-fetch-path-p fetch prior ghost edge rom ref)
                (s14-slot-and-fetch-samples-agree-p slot fetch ref))
    (s14-slot-and-fetch-samples-agree-p (s14-fitted-slot-history-next pins prior ref slot)
      (s14-actual-two-fetch-path-next pins prior ghost edge ref fetch)
      (acl2::m5ds-next pins edge rom ref)))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age ref)) 0)
            (equal (nfix (acl2::tp-get :age ref)) 1))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-slot-and-fetch-samples-agree-p s14-fitted-slot-history-next
          s14-actual-two-fetch-path-next s14-fetch-witness-nth-uses-the-literal-field
          acl2::nfix-when-natp zp posp nfix natp binary-append (:e nth) (:e zp) (:e posp) (:e nfix) (:e endp)
          (:e equal) (:e <) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
