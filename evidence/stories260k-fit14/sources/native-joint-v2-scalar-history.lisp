; Keep the qualified past for all physical scalar banks on one pin prefix.
(in-package "SV")

(include-book "native-joint-v2-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-ordinary-fetch-clock-inputs" :dir :fit14-rom-context
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-v2-qualified-scalar-past-list-p (banks powerup prefix)
  (s14-ordinary-fetch-past-scalar-clocks-p banks (caddr (cddddr (cddddr prefix))) powerup))

(defthmd s14-v2-compulsory-reset-has-all-qualified-scalar-histories
  (s14-v2-qualified-scalar-past-list-p banks powerup (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal" :induct (len banks)
    :in-theory (union-theories '(s14-v2-qualified-scalar-past-list-p
          s14-v2-prefix-after-compulsory-reset s14-ordinary-fetch-past-scalar-clocks-p
          s14-scalar-literal-clock-history-inputs-p (:induction len) endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-v2-a-qualified-bank-list-supplies-each-scalar-history
  (implies (and (member-equal bank banks)
                (assoc-eq bank *s14-physical-scalar-registers*)
                (s14-v2-qualified-scalar-past-list-p banks powerup prefix))
    (s14-v2-qualified-scalar-past-p bank powerup prefix))
  :hints (("Goal"
    :induct (s14-ordinary-fetch-past-scalar-clocks-p banks (caddr (cddddr (cddddr prefix))) powerup)
    :in-theory (union-theories '(s14-v2-qualified-scalar-past-list-p
          s14-v2-qualified-scalar-past-p s14-ordinary-fetch-past-scalar-clocks-p
          (:induction s14-ordinary-fetch-past-scalar-clocks-p) member-equal
          endp (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-v2-the-next-checked-pin-retains-all-qualified-scalar-histories
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & &) prefix)
       (rx (cadr pins)))
    (implies (and (bitp (car pins)) (bitp rx) (equal pins (list (car pins) rx))
                  (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-qualified-scalar-past-list-p banks powerup prefix)
                  (s14-v2-prefix-selected-clock-data-p pins rom prefix)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (s14-scratch-original-write-clock rom ref))
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (s14-v2-qualified-scalar-past-list-p banks powerup (s14-v2-prefix-clock :x pins rom prefix))))
  :hints (("Goal"
    :induct (s14-ordinary-fetch-past-scalar-clocks-p banks (caddr (cddddr (cddddr prefix))) powerup)
    :in-theory (union-theories '(s14-v2-qualified-scalar-past-list-p
          s14-v2-qualified-scalar-past-p s14-ordinary-fetch-past-scalar-clocks-p
          (:induction s14-ordinary-fetch-past-scalar-clocks-p) endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-v2-the-next-checked-pin-retains-each-qualified-scalar-history
             (bank (car banks)))))))
