; Carry qualified scalar accesses along the same numbered history as the observer.
(in-package "SV")

(include-book "native-joint-v2-scalar-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-prefix-append" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-v2-qualified-scalar-past-p (bank powerup prefix)
  (s14-scalar-literal-clock-history-inputs-p bank
    (caddr (cddddr (cddddr prefix))) 1 (acl2::stories260k-fixed-rom)
    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset)))

(defthmd s14-v2-compulsory-reset-has-a-qualified-scalar-past
  (s14-v2-qualified-scalar-past-p bank powerup (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :in-theory (union-theories '(s14-v2-qualified-scalar-past-p s14-v2-prefix-after-compulsory-reset
          s14-scalar-literal-clock-history-inputs-p (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-v2-next-pin-preserves-the-qualified-scalar-past
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & &) prefix))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-qualified-scalar-past-p bank powerup prefix)
                  (equal pins (list (car pins) (cadr pins))) (bitp (car pins)) (bitp (cadr pins))
                  (s14-scalar-prefix-selected-data-p bank pins rom prior ref))
      (s14-v2-qualified-scalar-past-p bank powerup (s14-v2-prefix-clock :x pins rom prefix))))
  :hints (("Goal"
    :use ((:instance s14-v2-common-prefix-is-the-literal-scalar-endpoint (bank :x))
          (:instance s14-qualified-scalar-prefix-appends-the-current-literal-pins
            (rom (acl2::stories260k-fixed-rom))
            (past (caddr (cddddr (cddddr prefix)))))
          (:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
            (prior (car prefix))))
    :in-theory (union-theories '(s14-v2-qualified-scalar-past-p s14-v2-prefix-clock
          s14-v2-prefix-state-p s14-joined-service-invariant-p s14-joint-defined-scratch-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-a-checked-clock-and-retained-result-supply-the-scalar-clock
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & &) prefix)
       (rx (cadr pins)))
    (implies (and (bitp rx) (equal pins (list (car pins) rx))
                  (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-selected-clock-data-p pins rom prefix)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (s14-scratch-original-write-clock rom ref))
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (s14-scalar-prefix-selected-data-p bank pins rom prior ref)))
  :hints (("Goal"
    :use ((:instance s14-aligned-original-running-winner-selects-exactly-pc101-and-pc102-age-seven
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))))
          (:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins pins) (acl2::s (car (cddddr prefix)))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-selected-clock-data-p
          s14-joined-service-invariant-p s14-joint-defined-scratch-p s14-joined-arithmetic-selected-data-p
          s14-scalar-prefix-selected-data-p s14-scalar-prefix-selected-store-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-the-next-checked-pin-retains-each-qualified-scalar-history
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & &) prefix)
       (rx (cadr pins)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (bitp (car pins)) (bitp rx) (equal pins (list (car pins) rx))
                  (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-qualified-scalar-past-p bank powerup prefix)
                  (s14-v2-prefix-selected-clock-data-p pins rom prefix)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (s14-scratch-original-write-clock rom ref))
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (s14-v2-qualified-scalar-past-p bank powerup (s14-v2-prefix-clock :x pins rom prefix))))
  :hints (("Goal"
    :use (s14-v2-a-checked-clock-and-retained-result-supply-the-scalar-clock
          s14-v2-next-pin-preserves-the-qualified-scalar-past)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
