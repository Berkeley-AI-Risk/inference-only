; The literal service scratch invariant from reset uses the shared clock
; conditions and the selected physical data, independent of the probe bank.
(in-package "SV")

(include-book "native-joint-scratch-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-defined-scratch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-scratch-service-history-inputs (history edge rom prior ref)
  (if (endp history) t
    (let ((pins (car history)))
      (and (s14-service-numerical-clock-inputs pins rom prior ref)
           (s14-scratch-service-data-p pins rom prior ref)
           (s14-scratch-service-history-inputs (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(local
 (defthmd s14-a-service-clock-with-shared-readiness-preserves-every-chosen-scratch-row
   (let* ((rst (car pins)) (rx (cadr pins))
          (next (s14-public-native-high prior rst rx))
          (next-phase (s14-routed-uart-phase-next prior phase rst rx))
          (next-ref (acl2::m5ds-next pins edge rom ref))
          (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
          (next-defined (s14-scratch-service-defined-next bank pins rom ref defined)))
     (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                   (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
                   (s14-service-numerical-clock-inputs pins rom prior ref)
                   (s14-scratch-service-data-p pins rom prior ref))
       (s14-joint-defined-scratch-p bank probe rom tape
         next next-phase next-ref next-marks next-defined)))
   :hints (("Goal"
     :use (s14-aligned-scratch-service-data-qualifies-the-literal-service-storage-step
           s14-one-original-service-clock-preserves-the-joint-defined-scratch-invariant)
     :in-theory (union-theories '(s14-joint-defined-scratch-p) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-shared-fitted-clock-conditions-preserve-all-ordinary-scratch-words-through-the-service
  (let ((out (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
                  (s14-scratch-service-history-inputs history edge rom prior ref))
      (s14-joint-defined-scratch-p bank probe rom tape
        (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))))
  :hints (("Goal"
    :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
    :in-theory (union-theories '(s14-joint-defined-scratch-prefix s14-scratch-service-history-inputs
          s14-a-service-clock-with-shared-readiness-preserves-every-chosen-scratch-row
          endp car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-actual-scratch-invariant-from-reset-needs-only-the-shared-clock-and-data-conditions
  (let* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref (acl2::tp-reset))
         (out (s14-joint-defined-scratch-prefix bank history 1 rom prior nil ref nil nil)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-scratch-service-history-inputs history 1 rom prior ref))
      (s14-joint-defined-scratch-p bank probe rom tape
        (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))))
  :hints (("Goal"
    :use (s14-compulsory-reset-establishes-the-joint-defined-scratch-invariant
          (:instance s14-shared-fitted-clock-conditions-preserve-all-ordinary-scratch-words-through-the-service
            (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil)))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
