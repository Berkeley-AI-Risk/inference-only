; Track scalar storage and its original cold definitions through every service edge.
(in-package "SV")

(include-book "native-joint-scalar-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-fitted-scalar-service-prefix (history edge rom prior phase ref marks)
  (if (endp history) (list prior phase ref marks)
    (let* ((pins (car history))
           (rst (car pins))
           (rx (cadr pins)))
      (s14-fitted-scalar-service-prefix (cdr history) (1+ edge) rom
        (s14-public-native-high prior rst rx)
        (s14-routed-uart-phase-next prior phase rst rx)
        (acl2::m5ds-next pins edge rom ref)
        (s14-original-service-cold-marks-next pins rom ref marks)))))

(defun s14-scalar-literal-clock-history-inputs-p (bank history edge rom prior phase ref)
  (declare (xargs :measure (acl2-count history)
    :hints (("Goal" :in-theory (disable s14-public-native-high acl2::m5ds-next
                                        s14-routed-uart-phase-next)))))
  (if (endp history) t
    (let* ((pins (car history))
           (rst (car pins))
           (rx (cadr pins)))
      (and (s14-joint-public-and-storage-alignment rom prior phase ref)
           (implies (equal (acl2::m5ds-phase pins ref) :run)
             (s14-scalar-qualified-original-clock bank prior rx rom ref))
           (s14-scalar-literal-clock-history-inputs-p bank (cdr history) (1+ edge) rom
             (s14-public-native-high prior rst rx)
             (s14-routed-uart-phase-next prior phase rst rx)
             (acl2::m5ds-next pins edge rom ref))))))

(defund s14-scalar-literal-history-state-p (bank prior ref marks rom tape)
  (and (s14-original-service-cold-state-p ref marks)
       (s14-native-defined-scalar-agrees bank marks prior (acl2::tp-get :ram ref) rom tape)))

(defthmd s14-one-fitted-service-clock-preserves-every-defined-scalar-and-the-source-cold-state
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-scalar-literal-history-state-p bank prior ref marks rom tape)
                (implies (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-scalar-qualified-original-clock bank prior (cadr pins) rom ref)))
    (s14-scalar-literal-history-state-p bank (s14-public-native-high prior (car pins) (cadr pins))
      (acl2::m5ds-next pins edge rom ref)
      (s14-original-service-cold-marks-next pins rom ref marks) rom tape))
  :hints (("Goal"
    :use (s14-a-running-service-scalar-store-updates-the-original-initialized-value
          s14-aligned-original-service-clock-preserves-earlier-source-definitions)
    :in-theory (union-theories '(s14-scalar-literal-history-state-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-literal-service-prefix-preserves-every-defined-fitted-scalar
  (let ((out (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scalar-literal-history-state-p bank prior ref marks rom tape)
                  (s14-scalar-literal-clock-history-inputs-p bank history edge rom prior phase ref))
      (s14-scalar-literal-history-state-p bank (car out) (caddr out) (cadddr out) rom tape)))
  :hints (("Goal"
    :induct (s14-fitted-scalar-service-prefix history edge rom prior phase ref marks)
    :in-theory (union-theories '(s14-fitted-scalar-service-prefix
          s14-scalar-literal-clock-history-inputs-p endp car-cons cdr-cons
          s14-one-fitted-service-clock-preserves-every-defined-scalar-and-the-source-cold-state)
       (theory 'minimal-theory)))))

(local
 (defthmd s14-scalar-literal-reset-has-no-source-definitions
   (s14-scalar-literal-history-state-p bank prior (acl2::tp-reset) nil rom tape)
   :hints (("Goal"
     :in-theory (union-theories '(s14-scalar-literal-history-state-p
           s14-native-defined-scalar-agrees s14-original-service-cold-state-p
           acl2::s14-word-defined acl2::tp-get assoc-equal bitops::logbitp-n-0
           (:e acl2::tp-reset) (:e endp) (:e cdr) (:e nfix) (:e equal)
           (:e member-equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-scalar-literal-prefix-agrees-from-any-modeled-powerup
  (let* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref (acl2::tp-reset))
         (out (s14-fitted-scalar-service-prefix history 1 rom prior nil ref nil)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-scalar-literal-clock-history-inputs-p bank history 1 rom prior nil ref))
      (s14-scalar-literal-history-state-p bank (car out) (caddr out) (cadddr out) rom tape)))
  :hints (("Goal"
    :use ((:instance s14-scalar-literal-reset-has-no-source-definitions
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1)))
          (:instance s14-literal-service-prefix-preserves-every-defined-fitted-scalar
             (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil)))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
