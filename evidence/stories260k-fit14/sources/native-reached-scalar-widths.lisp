; Bind the original scalar range proof to the fitted signed FETCH catalog.
(in-package "SV")

(include-book "native-scalar-m1-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-scalar-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s14-original-scalar-widths-are-the-fitted-signed-observer-widths
  (implies (assoc-eq bank *s14-physical-scalar-registers*)
    (and (equal (s14-scalar-m1-width bank) (acl2::m5d-original-scalar-width bank))
         (equal (nth 8 (s14-scalar-native-lane bank)) 1)))
  :hints (("Goal"
    :in-theory (union-theories '(assoc-equal (:e s14-scalar-m1-width) (:e s14-scalar-native-lane)
      (:e acl2::m5d-original-scalar-width) nth (:e nth) (:e consp) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-every-selected-reached-original-scalar-read-fits-the-actual-observer
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
         (tape (acl2::tp-get :tape ref))
         (addr (list bank)))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (acl2::m5d-reference-cursor ref)
                         (acl2::m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit))
                  (assoc-eq bank *s14-physical-scalar-registers*)
                  (assoc-equal addr (cadr (acl2::m5d-inflight rom ref))))
      (signed-byte-p (s14-scalar-m1-width bank)
                     (acl2::tp-read addr (acl2::tp-get :ram ref) rom tape))))
  :hints (("Goal"
    :use (s14-original-scalar-widths-are-the-fitted-signed-observer-widths
          (:instance acl2::m5d-every-selected-original-scalar-read-fits
            (acl2::history history) (acl2::edge edge) (acl2::bank bank)
            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
    :in-theory (union-theories '(assoc-equal (:e acl2::m5d-original-scalar-width)
       (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-every-reached-original-scalar-retirement-fits-the-actual-lane
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
         (tape (acl2::tp-get :tape ref))
         (tx (acl2::tp-get :txn ref)))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (acl2::m5d-reference-cursor ref)
                         (acl2::m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len tape) (1+ limit))
                  (acl2::tp-get :plan ref) (posp (acl2::tp-get :age ref))
                  (assoc-eq bank *s14-physical-scalar-registers*)
                  (equal (nth 2 tx) (list bank)))
      (signed-byte-p (s14-scalar-m1-width bank) (nth 3 tx))))
  :hints (("Goal"
    :use (s14-original-scalar-widths-are-the-fitted-signed-observer-widths
          (:instance acl2::m5d-every-original-scalar-retirement-value-fits
            (acl2::history history) (acl2::edge edge) (acl2::bank bank)
            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
    :in-theory (union-theories '(assoc-equal (:e acl2::m5d-original-scalar-width)
       (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
