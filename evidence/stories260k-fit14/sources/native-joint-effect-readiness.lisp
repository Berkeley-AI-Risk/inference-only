; The joined service invariant provides the shared controls for the literal
; V2 effect history. Its remaining inputs are the clock's physical data.
(in-package "SV")

(include-book "native-joint-service-invariant" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-service-v2" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-effect-ready-board-satisfies-the-approved-v2-record-statement
  (let* ((cold (s14-native-cold powerup))
         (initial (acl2::tp-reset))
         (after (s14-public-native-high cold 0 1))
         (rom (acl2::stories260k-fixed-rom))
         (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (s14-effect-history-ready history after nil 1 rom initial)
      (and (consp records)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (acl2::tp-v2-matches history (cdr records) 1 rom initial))))
  :hints (("Goal"
    :use ((:instance s14-effect-ready-history-supplies-joint-service-readiness
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (ghost nil) (edge 1) (rom (acl2::stories260k-fixed-rom)) (ref (acl2::tp-reset)))
          (:instance s14-phase-ready-literal-board-run-from-reset-matches-v2-effects
            (rom (acl2::stories260k-fixed-rom)))
          s14-joint-ready-board-needs-only-the-remaining-literal-effects)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(include-book "native-fitted-fetch-payload" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-joined-v2-fetch-readiness-only-needs-the-selected-fitted-payloads
   (let ((age (nfix (acl2::tp-get :age ref))) (rx (cadr pins)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (s14-scratch-service-data-p pins rom prior ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (or (equal age 0) (equal age 1))
                   (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref))
       (s14-effect-history-fetch-ready prior rx rom ref)))
   :hints (("Goal"
     :use (s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
           (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-scratch-service-data-p s14-fitted-fetch-payloads-agree-with-original-instruction
          s14-effect-history-fetch-ready (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-final-slot-is-the-original-scratch-write-edge
   (equal (s14-m1-slot-final-p ref rom) (s14-scratch-original-write-clock rom ref))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-slot-final-p s14-scratch-original-write-clock
          s14-m1-effective-txn s14-scratch-original-txn)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reserved-nonwrite-service-age-uses-the-actual-fitted-offslot
   (let ((age (nfix (acl2::tp-get :age ref))) (view (m5d-vg-cursor-view prior)))
     (implies (and (bitp (cadr pins)) (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (or (equal age 7) (equal age 127))
                   (not (s14-m1-slot-final-p ref rom)))
        (s14-offslot-cursor-p (nth 2 view) view)))
   :hints (("Goal"
     :use (s14-aligned-nonfetch-nonwrite-clock-is-interior-or-offslot
           s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
           s14-aligned-original-running-clock-has-fitted-busy-and-age
           s14-original-final-slot-is-the-original-scratch-write-edge)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-effect-between-port-clocks s14-effect-between-memory-ages
          (:e member-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-released-status-follows-from-the-joined-cursor-status
   (implies (s14-native-cursor-status-state-known prior)
     (s14-native-non-exp-cursor-status-state-known prior))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env prior) (boolmasks *s14-cursor-additional-status-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (needed *s14-non-exp-cursor-additional-status-masks*)
                      (supplied *s14-cursor-additional-status-masks*) (env prior)))
     :in-theory (union-theories '(s14-native-cursor-status-state-known
           s14-native-non-exp-cursor-status-state-known
           (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defund s14-aligned-v2-phase-payloads-p (pins prior ghost rom ref)
  (implies (equal (acl2::m5ds-phase pins ref) :run)
    (let ((rx (cadr pins)) (age (nfix (acl2::tp-get :age ref))))
      (cond ((or (equal age 0) (equal age 1))
             (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref))
            ((equal age 2) (s14-effect-history-issue-ready prior rx ghost ref))
            ((or (equal age 7) (equal age 127))
             (cond ((s14-m1-active-completion-p ref rom)
                    (s14-effect-history-retire-ready prior rx rom ref))
                   ((s14-m1-slot-final-p ref rom)
                    (s14-effect-history-store-ready prior rx ref))
                   (t t)))
            (t t)))))

(defthmd s14-joined-fitted-clock-and-its-selected-payloads-supply-v2-readiness
  (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (s14-joined-service-clock-obligations-p pins rom prior ref)
                (s14-aligned-v2-phase-payloads-p pins prior ghost rom ref))
    (s14-effect-history-sample-ready pins prior ghost rom ref))
  :hints (("Goal"
    :use (s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
          s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
          s14-effect-released-status-follows-from-the-joined-cursor-status
          s14-joined-v2-fetch-readiness-only-needs-the-selected-fitted-payloads
          s14-reserved-nonwrite-service-age-uses-the-actual-fitted-offslot)
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-effect-history-sample-ready s14-aligned-v2-phase-payloads-p s14-joint-service-sample-ready
          (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
