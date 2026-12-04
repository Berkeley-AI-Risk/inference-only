; Strengthen the public service invariant with original source marks and the
; corresponding values of initialized fitted scratch rows.
(in-package "SV")

(include-book "native-joint-scratch-source-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-joint-defined-scratch-p
    (bank probe rom tape prior phase ref marks defined)
  (and (s14-joint-public-and-storage-alignment rom prior phase ref)
       (s14-original-service-cold-state-p ref marks)
       (s14-scratch-marker-implies-row-defined bank probe marks defined)
       (s14-scratch-defined-words-agree bank prior (acl2::tp-get :ram ref) defined rom tape)))

(defthmd s14-one-original-service-clock-preserves-the-joint-defined-scratch-invariant
  (let* ((rst (car pins))
         (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-phase (s14-routed-uart-phase-next prior phase rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
         (next-defined (s14-scratch-service-defined-next bank pins rom ref defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
                  (s14-service-numerical-clock-inputs pins rom prior ref)
                  (s14-scratch-service-write-ready-p bank pins prior rom ref))
      (s14-joint-defined-scratch-p
        bank probe rom tape next next-phase next-ref next-marks next-defined)))
  :hints (("Goal"
    :use (s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
          s14-aligned-original-service-clock-preserves-earlier-source-definitions
          s14-original-service-marks-and-defined-ordinary-rows-advance-together
          s14-qualified-original-service-clock-preserves-the-defined-scratch-words)
    :in-theory (union-theories '(s14-joint-defined-scratch-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-compulsory-reset-establishes-the-joint-defined-scratch-invariant
  (let ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
        (ref (acl2::tp-reset)))
    (s14-joint-defined-scratch-p bank probe rom tape after nil ref nil nil))
  :hints (("Goal"
    :use (s14-compulsory-reset-establishes-joint-public-and-storage-alignment
          (:instance s14-native-cold-scratch-needs-no-physical-initialization
             (physical (s14-public-native-high (s14-native-cold powerup) 0 1))
             (ram (acl2::tp-get :ram (acl2::tp-reset)))))
    :in-theory (union-theories '(s14-joint-defined-scratch-p s14-original-service-cold-state-p
          s14-scratch-marker-implies-row-defined acl2::s14-word-defined acl2::tp-get
          assoc-equal bitops::logbitp-n-0 (:e acl2::tp-reset)
          (:e consp) (:e nfix) (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not-induct t)))

(defun s14-joint-defined-scratch-prefix (bank history edge rom prior phase ref marks defined)
  (if (endp history)
      (list prior phase ref marks defined)
    (let* ((pins (car history))
           (rst (car pins))
           (rx (cadr pins)))
      (s14-joint-defined-scratch-prefix bank (cdr history) (1+ edge) rom
        (s14-public-native-high prior rst rx)
        (s14-routed-uart-phase-next prior phase rst rx)
        (acl2::m5ds-next pins edge rom ref)
        (s14-original-service-cold-marks-next pins rom ref marks)
        (s14-scratch-service-defined-next bank pins rom ref defined)))))

(defthmd s14-qualified-service-history-preserves-the-joint-defined-scratch-invariant
  (let ((out (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
                  (s14-service-numerical-history-inputs history edge rom prior ref)
                  (s14-scratch-service-write-ready-history-p bank history edge prior rom ref))
      (s14-joint-defined-scratch-p bank probe rom tape
        (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))))
  :hints (("Goal"
    :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
    :in-theory (union-theories '(s14-joint-defined-scratch-prefix s14-service-numerical-history-inputs
          s14-scratch-service-write-ready-history-p s14-one-original-service-clock-preserves-the-joint-defined-scratch-invariant
          endp car-cons cdr-cons)
      (theory 'minimal-theory)))))
