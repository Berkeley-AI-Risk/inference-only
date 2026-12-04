; Apply the parked and reset scalar frame to the original command phases.
(in-package "SV")

(include-book "native-scalar-port-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-parked-numerical" :dir :fit14-joint :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-a-released-nonrunning-original-phase-is-clear-or-has-no-plan
   (implies (and (equal (car pins) 1)
                 (acl2::m5ds-exclusive-reference-owner-p ref)
                 (not (equal (acl2::m5ds-phase pins ref) :run)))
     (or (not (acl2::tp-get :plan ref))
         (and (not (acl2::tp-get :tx ref)) (s14-effect-m1-clear-p (s14-m1-received-frame ref)))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
     :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame
            s14-m1-received-frame s14-effect-m1-clear-p mv-nth (:e mv-nth) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reset-clear-step-and-parked-service-hold-the-nine-scalar-cells-and-operand-latches
  (let* ((rst (car pins)) (rx (cadr pins))
         (clock (s14-scalar-clock-word bank prior rst rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (bitp rst) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (not (equal (acl2::m5ds-phase pins ref) :run)))
      (and (equal (car clock) 0) (equal (cadr clock) 0)
           (equal (s14-scalar-observed-storage bank (s14-public-native-high prior rst rx))
                  (s14-scalar-observed-storage bank prior)))))
  :hints (("Goal"
    :cases ((equal (car pins) 1))
    :use (s14-a-released-nonrunning-original-phase-is-clear-or-has-no-plan
          (:instance s14-physical-reset-holds-the-nine-scalar-cells-and-their-fetch-latches (rx (cadr pins)))
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance s14-effect-physical-parked-domain-is-exactly-m1-idle-or-an-accepted-clear (s ref) (rx (cadr pins)))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1) (rx (cadr pins)))
          (:instance s14-measured-parked-and-quiet-clocks-disable-the-nine-fitted-scalar-ports (rst 1) (rx (cadr pins)))
          (:instance s14-both-scalar-ports-advance-together-from-the-prior-registers (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
                  s14-native-legal-control-statep s14-scalar-store-step
                  s14-scalar-observed-storage bitp (:e bitp) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-disabled-scalar-write-retains-the-old-physical-cell
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (bitp rst) (bitp rx)
                (equal (cadr (s14-scalar-clock-word bank prior rst rx)) 0))
    (equal (s14-scalar-actual-word bank nil (s14-public-native-high prior rst rx))
           (s14-scalar-actual-word bank nil prior)))
  :hints (("Goal"
    :use ((:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge (readp nil)))
    :in-theory (union-theories '(s14-scalar-clock-word (:e booleanp) (:e bitp)
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
