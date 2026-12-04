; Share one literal pin prefix for the nine scalar cells and the public winner.
(in-package "SV")

(include-book "native-scalar-service-qualifier" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-service-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-winner-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-scalar-service-clock-inputs-p (bank pins rom prior phase ref)
  (let* ((rst (car pins)) (rx (cadr pins))
         (view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (s14-joint-public-and-storage-alignment rom prior phase ref)
         (acl2::m5ds-exclusive-reference-owner-p ref)
         (s14-native-non-exp-cursor-status-state-known prior)
         (implies (equal (acl2::m5ds-phase pins ref) :run)
           (and (implies (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
                (implies (and (s14-scratch-original-write-clock rom ref)
                              (not (s14-event-cursor-can-complete view)))
                  (s14-retained-scalar-destination-matches-the-scheduled-bank-p bank prior rom ref))
                (s14-scalar-service-result-cut-p bank pins prior rom ref)
                (s14-winner-service-result-cut-p pins rom prior ref))))))

(defun s14-scalar-service-pin-history-inputs-p (bank history edge rom prior phase ref)
  (declare (xargs :measure (acl2-count history)
    :hints (("Goal" :in-theory (disable s14-public-native-high acl2::m5ds-next
                                        s14-routed-uart-phase-next)))))
  (if (endp history) t
    (let* ((pins (car history))
           (rst (car pins))
           (rx (cadr pins)))
      (and (s14-scalar-service-clock-inputs-p bank pins rom prior phase ref)
           (s14-scalar-service-pin-history-inputs-p bank (cdr history) (1+ edge) rom
             (s14-public-native-high prior rst rx)
             (s14-routed-uart-phase-next prior phase rst rx)
             (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-scalar-service-inputs-give-the-original-clock-qualifier-and-public-winner
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (s14-scalar-service-clock-inputs-p bank pins rom prior phase ref))
    (and (s14-joint-public-and-storage-alignment rom prior phase ref)
         (implies (equal (acl2::m5ds-phase pins ref) :run)
           (s14-scalar-qualified-original-clock bank prior (cadr pins) rom ref))
         (s14-native-winner-bits-known (s14-public-native-high prior (car pins) (cadr pins)))))
  :hints (("Goal"
    :use (s14-aligned-running-clock-qualifies-each-original-scalar-cell
          s14-each-aligned-service-clock-preserves-the-actual-public-winner-mask
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-scalar-service-clock-inputs-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-scalar-prefix-provider-cuts-derive-the-original-clock-qualifiers
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (s14-scalar-service-pin-history-inputs-p bank history edge rom prior phase ref))
    (s14-scalar-literal-clock-history-inputs-p bank history edge rom prior phase ref))
  :hints (("Goal"
    :induct (s14-scalar-service-pin-history-inputs-p bank history edge rom prior phase ref)
    :in-theory (union-theories '(s14-scalar-service-pin-history-inputs-p
          s14-scalar-literal-clock-history-inputs-p endp car-cons cdr-cons
          s14-scalar-service-inputs-give-the-original-clock-qualifier-and-public-winner)
       (theory 'minimal-theory)))))

(defthmd s14-scalar-service-prefix-preserves-the-real-winner-mask
  (let ((out (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-native-winner-bits-known prior)
                  (s14-scalar-service-pin-history-inputs-p bank history edge rom prior phase ref))
      (s14-native-winner-bits-known (car out))))
  :hints (("Goal"
    :induct (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks)
    :in-theory (union-theories '(s14-fitted-scalar-service-prefix
          s14-scalar-service-pin-history-inputs-p endp car-cons cdr-cons
          s14-scalar-service-inputs-give-the-original-clock-qualifier-and-public-winner)
       (theory 'minimal-theory)))))

(defthmd s14-from-any-modeled-powerup-the-literal-service-prefix-carries-all-defined-scalars-and-winner
  (let* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref (acl2::tp-reset))
         (out (s14-fitted-scalar-service-prefix history 1 rom prior nil ref nil)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scalar-service-pin-history-inputs-p bank history 1 rom prior nil ref))
      (and (s14-native-defined-scalar-agrees bank (cadddr out) (car out)
             (acl2::tp-get :ram (caddr out)) rom tape)
           (s14-original-service-cold-state-p (caddr out) (cadddr out))
           (s14-native-winner-bits-known (car out)))))
  :hints (("Goal"
    :use (s14-literal-cold-reset-establishes-the-public-winner-mask
          (:instance s14-scalar-prefix-provider-cuts-derive-the-original-clock-qualifiers
            (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)))
          (:instance s14-scalar-service-prefix-preserves-the-real-winner-mask
            (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil))
          s14-scalar-literal-prefix-agrees-from-any-modeled-powerup)
    :in-theory (union-theories '(s14-scalar-literal-history-state-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
