; Use the joint service invariant to prove a fetched ordinary operand was
; initialized before the clock, and read its literal original value.
(in-package "SV")

(include-book "native-joint-defined-scratch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-source-ready" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-actual-key" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-enabled-port-contract" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-an-ordinary-service-operand-is-a-scratch-reference
   (implies (assoc-eq (car arg) acl2::*s14-scratch-layout*)
     (and (consp arg) (not (acl2::s14-outside-scratch (car arg)))))
   :hints (("Goal"
     :cases ((consp arg))
     :in-theory (union-theories '(assoc-equal acl2::s14-outside-scratch member-equal
                   (:e car) (:e cdr) (:e consp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-an-ordinary-service-address-retains-the-argument-bank
   (equal (car (acl2::tp-address arg env)) (car arg))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-address car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))))))

(defthmd s14-current-original-ordinary-operand-has-a-defined-fitted-row
  (let* ((rx (cadr pins))
         (dec (acl2::s14-cold-current-decode ref))
         (bank (car arg))
         (key (acl2::tp-address arg (cadr dec)))
         (probe (s14-flat-address key)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                  (s14-joint-defined-scratch-p bank probe rom (acl2::tp-get :tape ref)
                    prior phase ref marks defined)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal arg (cddar dec)))
      (and (member-equal probe defined)
           (equal (s14-scratch-logical-port-address bank nil prior rx) probe))))
  :hints (("Goal"
    :use (s14-aligned-running-state-proves-the-fitted-scratch-address-domain
          s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          s14-aligned-scratch-address-is-the-literal-original-service-key
          s14-an-ordinary-service-operand-is-a-scratch-reference
          (:instance s14-an-ordinary-service-address-retains-the-argument-bank
            (env (cadr (acl2::s14-cold-current-decode ref))))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          s14-running-original-service-marks-each-current-ordinary-operand
          (:instance s14-selected-original-scratch-argument-supplies-an-in-bounds-physical-port-address
            (bank (car arg)) (wr nil) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
         s14-joint-service-agrees m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
         acl2::m5d-engine-valid s14-scratch-reached-cursor-agrees
         s14-scratch-address-keyp s14-scratch-marker-implies-row-defined
         booleanp (:e booleanp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-selected-ordinary-service-operand-captures-the-existing-original-value
  (let* ((rx (cadr pins))
         (dec (acl2::s14-cold-current-decode ref))
         (bank (car arg))
         (layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (key (acl2::tp-address arg (cadr dec)))
         (probe (s14-flat-address key))
         (tape (acl2::tp-get :tape ref)))
    (implies (and layout (bitp rx)
                  (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal arg (cddar dec))
                  (equal (s14-scratch-sampled-read-enable bank prior rx) 1))
      (equal (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx))
             (loghead (cadddr layout) (acl2::tp-read key (acl2::tp-get :ram ref) rom tape)))))
  :hints (("Goal"
    :use (s14-aligned-running-state-proves-the-fitted-scratch-address-domain
          s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          s14-current-original-ordinary-operand-has-a-defined-fitted-row
          s14-aligned-scratch-address-is-the-literal-original-service-key
          (:instance s14-an-enabled-original-scratch-operand-reaches-the-fitted-fetch-register-with-its-m1-value
            (rx (cadr pins)) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-scratch-reached-cursor-agrees)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
