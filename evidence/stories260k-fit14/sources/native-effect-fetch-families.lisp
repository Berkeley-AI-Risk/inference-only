(in-package "SV")
(include-book "native-effect-fetch-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
; Every measured address has a family, including a cold invalid address.
(defun s14-fetch-address-family (addr)
 (case (car addr)
  (:unobserved-address (cadr addr))
  (:physical-weight-address :weights)
  (:rom (case (cadr addr) ((:cos :sin) :rotary) (:exp :exp) (otherwise :weights)))
  (otherwise (car addr))))
(defun s14-fetch-trained-layout-p (rows)
 (if (endp rows) t (and (not (member-eq (caar rows) '(:cos :sin :exp))) (s14-fetch-trained-layout-p (cdr rows)))))
(assert-event (s14-fetch-trained-layout-p *s14-table-geometry*))
(local (defthmd s14-fetch-classify-physical-trained-address
 (implies (s14-fetch-trained-layout-p rows) (equal (s14-fetch-address-family (s14-probe-trained-address flat rows)) :weights))
 :hints (("Goal" :induct (s14-probe-trained-address flat rows)
   :in-theory (union-theories '(s14-fetch-trained-layout-p s14-probe-trained-address s14-fetch-address-family member-equal
             endp (:e endp) car-cons cdr-cons (:e car) (:e cdr)) (theory 'minimal-theory))))))
(defun s14-fetch-original-bank-name-p (name)
 (not (member-eq name '(:rom :unobserved-address :physical-weight-address))))
(defthmd s14-fetch-any-genuine-native-address-reports-its-actual-bank-family
 (implies (s14-fetch-original-bank-name-p bank)
   (equal (s14-fetch-address-family (s14-probe-address bank a)) bank))
 :hints (("Goal" :in-theory (union-theories '(s14-fetch-original-bank-name-p s14-probe-address s14-fetch-address-family
      s14-fetch-classify-physical-trained-address (:e s14-fetch-trained-layout-p) member-equal endp
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun s14-fetch-port-families (locations)
 (if (endp locations) nil (cons (car (cadar locations)) (s14-fetch-port-families (cdr locations)))))
(defun s14-fetch-reversible-address-families (locations)
 (if (endp locations) t
  (and (s14-fetch-original-bank-name-p (car (cadar locations))) (s14-fetch-reversible-address-families (cdr locations)))))
(defun s14-fetch-row-addresses-identify-their-bank (rows)
 (if (endp rows) t
  (and (equal (s14-fetch-address-family (nth 2 (car rows))) (caar rows))
       (s14-fetch-row-addresses-identify-their-bank (cdr rows)))))
(defthmd s14-fetch-measured-read-addresses-name-the-selected-physical-banks
 (implies (s14-fetch-reversible-address-families locations)
  (let ((rows (s14-effect-sample-port-locations locations nil pre post)))
   (and (equal (strip-cars rows) (s14-fetch-port-families locations)) (s14-fetch-row-addresses-identify-their-bank rows)
        (alistp rows))))
 :hints (("Goal" :induct (len locations)
   :in-theory (union-theories '((:induction len) s14-effect-sample-port-locations s14-fetch-reversible-address-families
      s14-fetch-port-families s14-fetch-row-addresses-identify-their-bank strip-cars s14-lane-address
      s14-fetch-any-genuine-native-address-reports-its-actual-bank-family alistp endp nth
      (:e endp) (:e zp) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(local (defthmd s14-fetch-injective-measured-read
 (implies (and (s14-fetch-row-addresses-identify-their-bank rows)
               (member-equal e (s14-lane-events :read owner rows)))
     (member-equal (s14-fetch-address-family (nth 2 e)) (strip-cars rows)))
 :hints (("Goal" :induct (len rows)
    :in-theory (union-theories '((:induction len) s14-fetch-row-addresses-identify-their-bank s14-lane-events
      member-equal strip-cars nth endp (:e zp) (:e binary-+) (:e endp) car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd s14-fetch-distinct-selected-banks-cannot-emit-an-identical-native-read
 (implies (and (no-duplicatesp-equal (strip-cars rows)) (s14-fetch-row-addresses-identify-their-bank rows))
    (no-duplicatesp-equal (s14-lane-events :read owner rows)))
 :hints (("Goal" :induct (len rows) :in-theory (union-theories '((:induction len) s14-fetch-row-addresses-identify-their-bank
      s14-lane-events strip-cars no-duplicatesp-equal endp (:e endp) car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use ((:instance s14-fetch-injective-measured-read (rows (cdr rows))
      (e (list :read owner (nth 2 (car rows)) (nth 3 (car rows))))))
     :in-theory (union-theories '(s14-fetch-row-addresses-identify-their-bank s14-lane-events strip-cars
          no-duplicatesp-equal endp nth (:e zp) (:e binary-+) (:e endp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s14-fetch-remaining-bank-names (roles banks)
 (if (endp roles) banks (s14-fetch-remaining-bank-names (cdr roles) (remove1-equal (s14-role-name (car roles)) banks))))
(local (defthmd s14-fetch-remove-absent-name
 (implies (and (true-listp names) (not (member-equal x names))) (equal (remove1-equal x names) names))
 :hints (("Goal" :induct (len names) :in-theory (enable remove1-equal member-equal)))))
(local (defthm s14-fetch-different-bank-cannot-be-an-association
 (implies (and (consp row) (not (equal name (car row))) (alistp rows)) (not (equal (assoc-equal name rows) row)))
 :hints (("Goal" :induct (assoc-equal name rows) :in-theory (enable assoc-equal alistp)))))
(local (defthmd s14-fetch-remove-one-row-removes-only-its-bank-name
 (implies (alistp rows)
   (equal (strip-cars (if (assoc-equal name rows) (remove1-equal (assoc-equal name rows) rows) rows))
          (remove1-equal name (strip-cars rows))))
 :hints (("Goal" :induct (assoc-equal name rows)
        :in-theory (enable strip-cars alistp assoc-equal remove1-equal)))))
(local (defthm s14-fetch-alist-removing-any-one-row
 (implies (alistp rows) (alistp (remove1-equal row rows)))
 :hints (("Goal" :induct (len rows) :in-theory (enable alistp remove1-equal)))))
(local (defthmd s14-fetch-present-association-removal-strips-its-own-name
 (implies (and (alistp rows) (assoc-equal name rows))
    (equal (strip-cars (remove1-equal (assoc-equal name rows) rows)) (remove1-equal name (strip-cars rows))))
 :hints (("Goal" :use s14-fetch-remove-one-row-removes-only-its-bank-name :in-theory (theory 'minimal-theory)))))
(local (defthmd s14-fetch-missing-association-leaves-names-alone
 (implies (and (alistp rows) (not (assoc-equal name rows)))
   (equal (remove1-equal name (strip-cars rows)) (strip-cars rows)))
 :hints (("Goal" :use s14-fetch-remove-one-row-removes-only-its-bank-name :in-theory (theory 'minimal-theory)))))
(defthmd s14-fetch-unclaimed-real-rows-can-be-checked-by-their-bank-names-alone
 (implies (alistp rows) (equal (strip-cars (s14-unclaimed-read-rows roles rows))
                         (s14-fetch-remaining-bank-names roles (strip-cars rows))))
 :hints (("Goal" :induct (s14-unclaimed-read-rows roles rows)
   :in-theory (e/d (s14-unclaimed-read-rows s14-fetch-remaining-bank-names s14-fetch-present-association-removal-strips-its-own-name s14-fetch-missing-association-leaves-names-alone)
                  (assoc-equal remove1-equal strip-cars s14-role-name)))))
